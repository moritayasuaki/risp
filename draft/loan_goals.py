"""Backward analysis of known handle uses and owner accesses in an open body."""

def overlaps(a,b):
    return a[0]==b[0] and (a[1][:len(b[1])]==b[1] or b[1][:len(a[1])]==a[1])


def check(events, loans, obligations, fail):
    def backward(seq, live, uses):
        for kind, at, value in reversed(seq):
            if kind=="checked":
                after_live, after_uses = live.copy(), uses.copy()
                for segment in reversed(value):
                    live, uses = backward(segment, live, uses)
                    live.update(after_live)
                    uses = list(dict.fromkeys([*uses, *after_uses]))
                continue
            if kind=="fork":
                branches=[backward(arm,live.copy(),uses.copy()) for arm in value]
                live=set().union(*(active for active,_ in branches))
                uses=list(dict.fromkeys(e for _,future in branches for e in future))
                continue
            if kind=="hole":
                obligations[at]=(live.copy(),list(reversed(uses)))
                continue
            if kind=="pins":
                live.update(value)
                continue
            if kind=="issue":
                guard=value
                path,exclusive=loans[guard]
                live.discard(guard)
            elif kind in ("use","write-ref"):
                guard=value
                if guard not in loans:
                    continue
                path,_=loans[guard]
                live.add(guard)
                exclusive=kind=="write-ref"
            else:
                guard=None
                path=value
                exclusive=kind in ("move","write")
                uses.append((path,at,kind))
            if any(g!=guard and g in loans and overlaps(path,loans[g][0]) and
                   (exclusive or loans[g][1]) for g in live):
                fail(at)
        return live,uses
    backward(events,set(),[])
