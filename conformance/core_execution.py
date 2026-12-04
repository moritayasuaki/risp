"""Run portable calls and exact LF height boundaries on the independent Lean machine."""
import itertools
import json
from pathlib import Path
import re
import subprocess
import tempfile

from native import cases

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / '.lake/build/bin/coreCheck'
RUST = ROOT / 'target/debug/risp'


def run(args, *, data=None):
    return subprocess.check_output(args, input=data, cwd=ROOT, text=True)


def blocks(path):
    return re.findall(r'```lisp\n(.*?)\n```', (ROOT / path).read_text(), re.S)


def batch(file, rows):
    values = run([LEAN, file, 'batch'], data=''.join('\t'.join(args)+'\n' for args,_ in rows)).splitlines()
    assert len(values) == len(rows)
    for got,(args,want) in zip(values,rows):
        assert got == want or (want.endswith(':') and got.startswith(want)), (args,got,want)

def check_certificate(file, args, expected):
    result = run([LEAN, file, 'certify', *args, '--steps', '100000']).strip()
    match = re.fullmatch(r'\(return ([0-9]+) (.*)\)', result)
    assert match and match[2] == expected, (args, result, expected)
    steps = int(match[1])
    assert steps > 0
    batch(file, [
        (['certify', *args, '--steps', str(steps - 1)], f'(prefix {steps - 1})'),
        (['certify', *args, '--steps', str(steps)], result),
    ])


def family():
    # Four atoms, then two closures under the ordered binary cons constructor.
    atoms = [('nil',0,False), ('(num 7)',0,False), ('(bool #f)',0,False), ('(sym x)',0,False)]
    trees=atoms
    for _ in range(2):
        trees=atoms+[(f'(cons {head} {tail})',1+spine,True)
                     for (head,_,_),(tail,spine,_) in itertools.product(trees,repeat=2)]
    assert len(trees)==404
    for datum,spine,cons in trees:
        value=f'(datum {datum})'
        bit='(boolean #t)' if cons else '(boolean #f)'
        for name,want in [('exchange-live','(datum nil)'),('same-list',bit),
                          ('inspect-and-keep',f'(pair {bit} (pair (word {spine}) {value}))')]:
            yield ['run',name,value],want


def replay_rows(cases):
    for name,n,answer,height in cases:
        for k in range(height+3):
            yield ['replay',name,str(n),str(k)], 'StaticError:' if k<height else f'(word {answer})'


def main():
    subprocess.run(['lake','build','coreCheck'],cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
    subprocess.run(['cargo','build','--quiet','--offline','-p','risp-interpreter','--bin','risp'],cwd=ROOT,check=True)
    with tempfile.TemporaryDirectory(prefix='risp-lean-machine-') as tmp:
        f=Path(tmp)/'input.risp'
        curated=0
        for name,source,args,wanted in cases():
            f.write_text(source)
            runtime=run([RUST,'run',f,*args]).strip()
            if source.lstrip().startswith('(staged') or '(lf' in source:
                f.write_text(run([RUST,'residual',f]))
            lean=run([LEAN,f,'run',*args]).strip()
            assert (lean,runtime)==(wanted,wanted),(name,lean,runtime,wanted)
            check_certificate(f, args, wanted)
            curated+=1
        stdlib=list(family())
        f.write_text('\n'.join(s for s in blocks('spec/risp-interpreter-spec.md') if s.startswith(('(def is-cons ', '(def both-cons '))))
        batch(f,stdlib)
        for args, expected in stdlib[-3:]:
            check_certificate(f, args[1:], expected)
        spec=blocks('risp-replay-fuel.md')
        base=[('id',7,7,2),('inc',7,8,3),('nested',7,9,5),('indirect',7,8,4),('flat',7,7,4),
              ('choose',0,7,4),('choose',1,12,5),('discard',7,7,4),('tagged',7,7,4),
              ('borrowed',7,7,5),('via-word',7,7,6)]
        extra=json.loads((ROOT/'fuel/extra.json').read_text())
        count=0
        for source,witnesses in [(spec[0],base),((ROOT/'fuel/extra.risp').read_text(),extra),(spec[1],[('inc',7,8,4)])]:
            original=source
            if source.startswith('(staged'):
                source=run([RUST,'residual','-'],data=source)
            f.write_text(source)
            rows=list(replay_rows(witnesses))
            batch(f,rows)
            for args,expected in rows:
                _,name,n,k=args
                word=next(out for who,inp,out,_ in witnesses if who==name and str(inp)==n)
                lf=f'(lf (theorem observed (Returns (core {name}) {n} {word}) (by-run {name} {n} {k})))'
                module=original+'\n'+lf
                proc=subprocess.run([RUST,'check','-'],input=module,text=True,capture_output=True)
                assert (proc.returncode==0 if expected.startswith('(word') else proc.stderr.startswith('StaticError')), (args,expected,proc.stdout,proc.stderr)
            count+=len(rows)
        f.write_text((ROOT/'fuel/extra.risp').read_text())
        batch(f,[(['replay','forever','7',str(k)],'StaticError:') for k in (0,1,7,25,100)] +
              [(['certify','forever','--steps','255','(word 7)'],'(prefix 255)'),
               (['certify','missing','--steps','0'],'InterfaceError:'),
               (['certify','forever','--steps','0','(boolean #t)'],'InterfaceError:'),
               (['run','forever','--steps','0','(word 7)'],'Limit(runtime)'),
               (['run','forever','--steps','255','(word 7)'],'Limit(runtime)'),
               (['run','forever','--steps','0','(boolean #t)'],'InterfaceError:'),
               (['run','missing','--steps','0'],'InterfaceError:')])
    print(f'Lean and Rust agree on {curated} portable calls and {count} written LF bounds. '
          f'The Lean machine matched all {len(stdlib)} depth-two ownership observations.')
    print(f'Certified {curated + 3} complete calls, their exact return boundaries, and a recursive 255-step prefix.')


if __name__ == '__main__':
    main()
