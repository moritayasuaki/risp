"""Explicit applications of the two external Editor §22 demonstration rules."""

class Expansion:
    def __init__(self, forms, sites):
        self.origin = {}
        self.rules = {}
        self.used = set()
        self.steps = []
        self.sites = sites or {}
        self.forms = self.copy(forms, (), (), (), False)
        if self.used != set(self.sites):
            raise ValueError("expansion site is absent or inside an opaque quotation")

    def copy(self, x, src, dest, rules, opaque):
        self.origin[dest] = src
        self.rules[dest] = rules
        if not isinstance(x,list):
            return x
        rule = self.sites.get(src) if not opaque else None
        if rule:
            if not x or x[0] != rule:
                raise ValueError("expansion rule differs from the selected form")
            self.used.add(src)
            rules = (*rules,rule)
            self.rules[dest] = rules
            def operand(i, pos):
                return self.copy(x[i], src+(i,), dest+pos, rules, False)
            def inserted(value, pos):
                self.origin[dest+pos]=src
                self.rules[dest+pos]=rules
                return value
            if rule=="repeat-pair" and len(x)==2:
                result=[inserted("pair",(0,)),operand(1,(1,)),operand(1,(2,))]
            elif rule=="persist" and len(x)==3:
                inserted(None,(3,))
                result=[inserted("splice",(0,)),inserted([],(1,)),operand(1,(2,)),
                        [inserted("lift",(3,0)),operand(1,(3,1)),operand(2,(3,2))]]
            else:
                raise ValueError("unknown or malformed external expansion")
            self.steps.append((src,dest,rule))
            return result
        return [self.copy(n,src+(i,),dest+(i,),rules,opaque or (i==1 and x[:1]==["quote"]))
                for i,n in enumerate(x)]
