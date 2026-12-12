import SoundCalls

/-!
Executable value semantics for the ordinary typed IR. No type check occurs
during evaluation. Variables retain their values after moves and shared inputs
are snapshots. The ownership graph accounts for availability and loans
separately. Allocation identities, destruction and view constants (which are
closed and discarded) are unobservable in this model.
-/
namespace Risp.Core.Sound
open Risp.CallMachine (Value)
open Risp.Machine.Primitives (Values application_total)

abbrev Code := Store → Result (Value × Store)

def literal : Lit → Value
  | .unit => .unit
  | .word n => .word n
  | .bool b => .boolean b
  | .symbol s => .symbol s
  | .quoted d => .datum (Host.decorate 0 d)

def primitive : Prim → List Value → Result Value
  | .pair .., [a,b] => .ok (.pair a b)
  | .cons, [.datum a,.datum b] => .ok (.datum (.cons 0 a b))
  | .toBoolDatum, [.boolean b] => .ok (.datum (.bool 0 b))
  | .toNumDatum, [.word n] => .ok (.datum (.num 0 n))
  | .toSymDatum, [.symbol s] => .ok (.datum (.sym 0 s))
  | .add, [.word a,.word b] => .ok (.word (a+b))
  | .isZero, [.word a] => .ok (.boolean (a == 0))
  | .symbolEqual, [.symbol a,.symbol b] => .ok (.boolean (a == b))
  | _, _ => .fault

def fetch (s : Store) : Option Value → Result (Value × Store)
  | some v => .ok (v,s)
  | none => .fault

def save : Option Store → Result (Value × Store)
  | some s => .ok (.unit,s)
  | none => .fault

def leave (r : Result (Value × Store)) := r.thenDo fun x => .ok (x.1,pop x.2)

def arguments : List Code → Store → Result (List Value × Store)
  | [], s => .ok ([],s)
  | c::cs, s => (c s).thenDo fun x =>
      (arguments cs x.2).thenDo fun xs => .ok (x.1::xs.1,xs.2)

def applyArgs (cs : List Code) (f : List Value → Result Value) : Code :=
  fun s => (arguments cs s).thenDo fun xs => (f xs.1).thenDo fun v => .ok (v,xs.2)

def inspect (p : Patterns) (shared : Bool) (arms : List Code) (v : Value) (s : Store) :
    Result (Value × Store) :=
  match arms,v with
  | [z,_,_,_,_], .datum (.nil _) => z s
  | [_,b,_,_,_], .datum (.bool _ x) => leave (b (bind s p.boolId (.boolean x)))
  | [_,_,n,_,_], .datum (.num _ x) => leave (n (bind s p.numId (.word x)))
  | [_,_,_,a,_], .datum (.sym _ x) => leave (a (bind s p.symId (.symbol x)))
  | [_,_,_,_,c], .datum (.cons _ x y) =>
      let put := if shared then snapshot else bind
      leave (leave (c (put (put s p.tailId (.datum y)) p.headId (.datum x))))
  | _,_ => .fault

def perform (m : Module) (call : Dispatch) (sub : Subst) : Op → List Code → Code
  | .literal l, [] => fun s => .ok (literal l,s)
  | .owner p _, [] | .share p, [] => fun s => fetch s (read s p)
  | .load i, [] | .reborrow i, [] => fun s => fetch s (load s i)
  | .touch i, [] => fun s => (fetch s (load s i)).thenDo fun _ => .ok (.unit,s)
  | .prim p, cs => applyArgs cs (primitive p)
  | .branch _, [cond,yes,no] => fun s => (cond s).thenDo fun x =>
      match x.1 with
      | .boolean b => if b then yes x.2 else no x.2
      | _ => .fault
  | .bind i .., [init,body] => fun s => (init s).thenDo fun x => leave (body (bind x.2 i x.1))
  | .borrow i u p none _, [body] => fun s => leave (body (borrow s i u p))
  | .borrow i u p (some name) _, [body] => fun s =>
      match m.program.views name with
      | none => .fault
      | some v => leave (body (borrow s i u { p with fields := p.fields ++ v.projection }))
  | .block _, [body] => body
  | .sequence _, [stmt,next] => fun s => (stmt s).thenDo fun x =>
      match x.1 with
      | .unit => next x.2
      | _ => .fault
  | .drop _, [c] => fun s => (c s).thenDo fun x => .ok (.unit,x.2)
  | .setRoot i, [c] => fun s => (c s).thenDo fun x => save (write x.2 ⟨i,[]⟩ x.1)
  | .replace p, [c] => fun s => (c s).thenDo fun x => save (write x.2 p x.1)
  | .write i, [c] => fun s => (c s).thenDo fun x => save (writeRef x.2 i x.1)
  | .call n ts, cs => applyArgs cs (call ⟨n,ts.map (Ty.subst sub)⟩)
  | .pointer n ts, [] => fun s => .ok (.function ⟨n,ts.map (Ty.subst sub)⟩,s)
  | .invoke .., cs => applyArgs cs (invoke call)
  | .inspect p none _, scrut::arms =>
      fun s => (scrut s).thenDo fun x => inspect p false arms x.1 x.2
  | .inspect p (some i) _, arms =>
      fun s => (fetch s (load s i)).thenDo fun x => inspect p true arms x.1 x.2
  | _, _ => fun _ => .fault

mutual
def eval (m : Module) (call : Dispatch) (sub : Subst) : Term → Code
  | .node op _ children => perform m call sub op (evalChildren m call sub children)
def evalChildren (m : Module) (call : Dispatch) (sub : Subst) : Forest → List Code
  | .nil => []
  | .cons t ts => eval m call sub t :: evalChildren m call sub ts
end

/-- Calls spend one unit of nesting depth. Siblings do not share a budget. -/
def run (m : Module) : Nat → Dispatch
  | 0 => fun _ _ => .timeout
  | n+1 => dispatch m fun sub s t => (eval m (run m n) sub t s).thenDo fun x => .ok x.1

def Post (g : Globals) (sub : Subst) (e : Env) (t : Ty) (x : Value × Store) : Prop :=
  CallMachine.Typed g x.1 (t.subst sub) ∧ Fits g sub e x.2

def Good (g : Globals) (sub : Subst) (e : Env) (t : Ty) (c : Code) : Prop :=
  ∀ s, Fits g sub e s → Safe (Post g sub e t) (c s)

inductive GoodKids (g : Globals) (sub : Subst) : List Code → List Request → Prop where
  | nil : GoodKids g sub [] []
  | cons : Good g sub e t.ty c → GoodKids g sub cs qs → GoodKids g sub (c::cs) ((e,t)::qs)

private theorem leave_ok (h : Safe (Post g sub ((i,slot)::e) t) res) :
    Safe (Post g sub e t) (leave res) :=
  h.thenDo fun _ x => And.intro x.1 (pop_ok x.2)

private theorem fetch_ok (fit : Fits g sub e s)
    (x : ∃ v, input = some v ∧ CallMachine.Typed g v (t.subst sub)) :
    Safe (Post g sub e t) (fetch s input) := by
  obtain ⟨v,rfl,ok⟩ := x
  exact And.intro ok fit

private theorem save_ok (x : ∃ s, output = some s ∧ Fits g sub e s) :
    Safe (Post g sub e .unit) (save output) := by
  obtain ⟨s,rfl,ok⟩ := x
  exact And.intro CallMachine.Typed.unit ok

private theorem arguments_ok {e : Env} {ts : List OperandType}
    (kids : GoodKids g sub cs (ts.map (fun t => (e,t)))) (fit : Fits g sub e s) :
    Safe (fun xs => Values g xs.1 (ts.map fun t => t.ty.subst sub) ∧ Fits g sub e xs.2)
      (arguments cs s) := by
  induction ts generalizing cs s with
  | nil => cases kids; exact And.intro Values.nil fit
  | cons t ts ih =>
    cases kids with
    | cons first rest =>
      apply Safe.thenDo (first s fit)
      intro x hx
      apply Safe.thenDo (ih rest hx.2)
      intro xs hxs
      exact And.intro (Values.cons hx.1 hxs.1) hxs.2

private theorem applyArgs_ok {e : Env} {ts : List OperandType} {f : List Value → Result Value}
    (kids : GoodKids g sub cs (ts.map (fun t => (e,t))))
    (step : ∀ vs, Values g vs (ts.map fun t => t.ty.subst sub) →
      Safe (fun v => CallMachine.Typed g v (t.subst sub)) (f vs)) :
    Good g sub e t (applyArgs cs f) := by
  intro s fit
  apply Safe.thenDo (arguments_ok kids fit)
  intro x hx
  apply Safe.thenDo (step x.1 hx.1)
  exact fun _ typed => And.intro typed hx.2

private theorem vals_ok {ts : List Ty} {f : List Value → Result Value}
    (kids : GoodKids g sub cs (vals e ts))
    (step : ∀ vs, Values g vs (ts.map (Ty.subst sub)) →
      Safe (fun v => CallMachine.Typed g v (t.subst sub)) (f vs)) :
    Good g sub e t (applyArgs cs f) := by
  apply applyArgs_ok (ts := ts.map OperandType.value)
  · simpa only [vals,List.map_map,Function.comp_def] using kids
  · simpa only [List.map_map,Function.comp_def,OperandType.ty] using step

private theorem actuals_ok {ps : List Formal} {f : List Value → Result Value}
    (kids : GoodKids g sub cs (actuals e ps))
    (step : ∀ vs, Values g vs (ps.map fun p => p.ty.subst sub) →
      Safe (fun v => CallMachine.Typed g v (t.subst sub)) (f vs)) :
    Good g sub e t (applyArgs cs f) := by
  apply applyArgs_ok (ts := ps.map fun p =>
    if p.mode = .shared then OperandType.descriptor p.ty else .value p.ty)
  · simpa only [actuals,List.map_map,Function.comp_def] using kids
  · have h (p : Formal) : (if p.mode = .shared then OperandType.descriptor p.ty else .value p.ty).ty = p.ty := by
      split <;> rfl
    simpa only [List.map_map,Function.comp_def,h] using step


private theorem view_valid {m : Module} (valid : m.valid = true)
    (found : m.program.views n = some v) : v.valid = true := by
  have member {xs : List (String × ViewSig)} (h : xs.lookup n = some v) : (n,v) ∈ xs := by
    induction xs with
    | nil => simp at h
    | cons pair xs ih =>
      obtain ⟨name,sig⟩ := pair
      by_cases eq : n = name
      · subst name
        simp at h
        simp [h]
      · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using h))
  simp only [Module.valid,Bool.and_eq_true,List.all_eq_true] at valid
  exact valid.1.2 _ (member (xs := m.views) found)

private theorem literal_ok (l : Lit) (ok : l.valid = true) :
    CallMachine.Typed g (literal l) (l.ty.subst sub) := by
  cases l with
  | unit => exact .unit
  | bool => exact .boolean
  | word => exact .word
  | symbol => exact .symbol ok
  | quoted d => exact .datum ((Host.decorate_valid d 0).trans ok)

private theorem inspect_ok {m : Module} {p : Patterns} {shared : Bool}
    (kids : GoodKids m.program.globals sub cs (armRequests e p shared t))
    (typed : CallMachine.Typed m.program.globals v .datum) (fit : Fits m.program.globals sub e s) :
    Safe (Post m.program.globals sub e t) (inspect p shared cs v s) := by
  cases kids; rename_i z rest
  cases rest; rename_i b rest
  cases rest; rename_i n rest
  cases rest; rename_i a rest
  cases rest; rename_i c rest
  cases rest
  cases typed with
  | datum valid =>
    rename_i d
    cases d with
    | nil => exact z s fit
    | bool => exact leave_ok (b _ (bind_ok _ _ fit .boolean))
    | num => exact leave_ok (n _ (bind_ok _ _ fit .word))
    | sym => exact leave_ok (a _ (bind_ok _ _ fit (.symbol valid)))
    | cons =>
      simp only [CallMachine.datumValid,Bool.and_eq_true] at valid
      cases shared
      · exact leave_ok (leave_ok (c _ (bind_ok _ _ (bind_ok _ _ fit (.datum valid.2)) (.datum valid.1))))
      · exact leave_ok (leave_ok (c _ (snapshot_ok _ (snapshot_ok _ fit (.datum valid.2)) (.datum valid.1))))

/-- One lemma per structural rule, including the cases where the scope or
the parameter mode changes. The hypothesis about calls is discharged by
induction on depth below. -/
theorem perform_safe {m : Module} (valid : m.valid = true) (calls : CallsOK m call)
    (copy : Generics.RespectsCopy bs sub) (scope : op.scoped bs = true)
    (rule : Rule m.program bs e op qs out)
    (kids : GoodKids m.program.globals sub cs qs) :
    Good m.program.globals sub e out.ty (perform m call sub op cs) := by
  cases rule with
  | literal =>
    cases kids
    exact fun _ fit => And.intro (literal_ok _ scope) fit
  | owner path _ | share path =>
    cases kids
    exact fun _ fit => fetch_ok fit (read_ok fit path)
  | load handle _ | reborrow handle =>
    cases kids
    exact fun _ fit => fetch_ok fit (load_ok fit handle)
  | touch handle =>
    cases kids
    intro s fit
    obtain ⟨v,h,_⟩ := load_ok fit handle
    simp only [perform,h]
    exact And.intro CallMachine.Typed.unit fit
  | prim =>
    apply vals_ok kids
    intro vs hv
    obtain ⟨v,k,app,typed⟩ := application_total (m := m) _ sub 0 hv
    cases app <;> exact typed
  | branch =>
    cases kids; rename_i cond rest
    cases rest; rename_i yes rest
    cases rest; rename_i no rest
    cases rest
    intro s fit
    apply Safe.thenDo (cond s fit)
    rintro ⟨v,next⟩ ⟨hv,ok⟩
    change CallMachine.Typed _ v .bool at hv
    cases hv with
    | boolean => rename_i b; cases b
                 · exact no next ok
                 · exact yes next ok
  | bind =>
    cases kids; rename_i init rest
    cases rest; rename_i body rest
    cases rest
    intro s fit
    apply Safe.thenDo (init s fit)
    exact fun _ x => leave_ok (body _ (bind_ok _ _ x.2 x.1))
  | borrow path u =>
    cases kids; rename_i body rest
    cases rest
    exact fun _ fit => leave_ok (body _ (borrow_ok _ _ fit path u))
  | via found path u =>
    cases kids; rename_i body rest
    cases rest
    intro s fit
    simp only [perform,found]
    exact leave_ok (body _ (borrow_ok _ _ fit (place_view path (view_valid valid found)) u))
  | block =>
    cases kids; rename_i body rest
    cases rest
    exact body
  | sequence =>
    cases kids; rename_i stmt rest
    cases rest; rename_i next rest
    cases rest
    intro s fit
    apply Safe.thenDo (stmt s fit)
    rintro ⟨v,state⟩ ⟨hv,ok⟩
    change CallMachine.Typed _ v .unit at hv
    cases hv
    exact next state ok
  | setRoot found =>
    cases kids; rename_i c rest
    cases rest
    intro s fit
    apply Safe.thenDo (c s fit)
    exact fun _ x => save_ok (write_ok x.2 (place_root found) x.1)
  | replace found =>
    cases kids; rename_i c rest
    cases rest
    intro s fit
    apply Safe.thenDo (c s fit)
    exact fun _ x => save_ok (write_ok x.2 found x.1)
  | write found =>
    cases kids; rename_i c rest
    cases rest
    intro s fit
    apply Safe.thenDo (c s fit)
    exact fun _ x => save_ok (writeRef_ok x.2 found x.1)
  | drop =>
    cases kids; rename_i c rest
    cases rest
    intro s fit
    apply Safe.thenDo (c s fit)
    exact fun _ x => And.intro CallMachine.Typed.unit x.2
  | call found inst =>
    exact actuals_ok kids (fun _ => direct_ok valid calls copy found inst)
  | pointer found inst owned =>
    cases kids
    exact fun _ fit => And.intro (pointer_ok valid copy found inst owned) fit
  | invoke => exact vals_ok kids (fun _ => invoke_ok calls)
  | matchOwned =>
    cases kids; rename_i scrut arms
    intro s fit
    apply Safe.thenDo (scrut s fit)
    exact fun _ x => inspect_ok arms x.1 x.2
  | matchShared found _ =>
    intro s fit
    obtain ⟨v,h,hv⟩ := load_ok fit found
    simp only [perform,h]
    exact inspect_ok kids hv fit

mutual
/-- Structural type safety with an arbitrary compatible lexical store. -/
theorem eval_safe {m : Module} (valid : m.valid = true) (calls : CallsOK m call)
    (copy : Generics.RespectsCopy bs sub) (typed : Typed m.program bs e t out) :
    Good m.program.globals sub e out.ty (eval m call sub t) := by
  cases typed with
  | node scope _ rule kids =>
    exact perform_safe valid calls copy scope rule (children_safe valid calls copy kids)
theorem children_safe {m : Module} (valid : m.valid = true) (calls : CallsOK m call)
    (copy : Generics.RespectsCopy bs sub) (typed : Children m.program bs ts qs) :
    GoodKids m.program.globals sub (evalChildren m call sub ts) qs := by
  cases typed with
  | nil => exact .nil
  | cons t ts => exact .cons (eval_safe valid calls copy t) (children_safe valid calls copy ts)
end

/-- The induction hypothesis is uniform in callee, substitution, arguments
and caller. In particular a recursive call may change type arguments. -/
theorem run_safe {m : Module} (valid : m.valid = true) (depth : Nat) :
    CallsOK m (run m depth) := by
  induction depth with
  | zero => intro _ _ _ _ _; trivial
  | succ n ih =>
    apply dispatch_ok
    intro d mem sub s copy fit
    have typed := validated_module m valid d mem
    apply Safe.thenDo (eval_safe valid ih copy typed s fit)
    exact fun _ x => x.1

#print axioms eval_safe
#print axioms run_safe
end Risp.Core.Sound
