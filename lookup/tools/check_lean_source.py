"""Keep the Lean denotation of the shipped lookup example tied to its checked bodies."""
import json
from pathlib import Path

from reference import DATUM_ARMS, Program, fixture_sources


BEGIN = "-- BEGIN checked example"
END = "-- END checked example"
TYPES = {"U32": "UInt32", "Bool": "Bool", "Datum": "Datum", "Symbol": "String",
         ("catalog", "Lookup"): "Result"}


def function_name(function):
    return f"«{function.unit.name}.{function.name}»"


def expression(program, node, indent="  "):
    op, data, children = node.op, node.data, node.children

    def child(index):
        return expression(program, children[index], indent)

    if op == "var":
        return f"_x{data}"
    if op == "lit":
        return json.dumps(data)
    if op == "eq":
        return f"({child(0)} == {child(1)})"
    if op == "if":
        return f"(if {child(0)} then {child(1)} else {child(2)})"
    if op in ("call", "make"):
        if op == "call":
            name = function_name(program.functions[data])
        else:
            variant, tag = data
            name = f"{TYPES[variant]}.{program.variants[variant].arms[tag][0]}"
        return "(" + " ".join([name, *(child(i) for i in range(len(children)))]) + ")"
    if op == "match":
        start, counts, ty = data
        arms = DATUM_ARMS if ty == "Datum" else program.variants[ty].arms
        lines = [f"(match {child(0)} with"]
        for body, count, (tag, _) in zip(children[1:], counts, arms):
            pattern = " ".join([f".{tag}", *(f"_x{i}" for i in range(start, start + count))])
            lines.append(f"{indent}| {pattern} => {expression(program, body, indent + '  ')}")
        return "\n".join(lines) + ")"
    raise ValueError(f"unsupported checked expression {op}")


def definitions():
    program = Program(fixture_sources())
    if program.variants[("catalog", "Lookup")].arms != [("missing", ()), ("found", ("U32",))]:
        raise ValueError("the Lean Result representation differs from catalog.Lookup")
    for name in ("lookup", "or-default"):
        program.exported("app", name)
    result = []
    for f in program.functions:
        params = " ".join(f"(_x{i} : {TYPES[ty]})" for i, (_, ty) in enumerate(f.params))
        result.append(f"def {function_name(f)} {params} : {TYPES[f.result]} :=\n  "
                      + expression(program, f.body))
    return "\n\n".join(result)


def main():
    source = (Path(__file__).resolve().parents[1] / "lean/Lookup.lean").read_text()
    if source.split(BEGIN)[1].split(END)[0].strip() != definitions():
        raise SystemExit("Lookup.lean differs from the linked Risp example. Review the changed definitions.")
    print("All six Lean function bodies match the linked example.")


if __name__ == "__main__":
    main()
