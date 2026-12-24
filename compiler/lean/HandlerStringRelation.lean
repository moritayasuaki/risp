import HandlerExtension
import HandlerComposition
import HandlerStringTerms

/-!
A world records successful text reads in execution order. Every occurrence
of a read gets a fresh position, even through a recursive call at the same
source location. A value that has already been computed keeps its meaning
under all extensions of the world.
-/
namespace Risp.HandlerGroup.Strings

open IOCompiler (Val)
open List

def mapText (f : String → String) : Val → Val
  | .str s => .str (f s)
  | .closed fn x => .closed (mapText f fn) (mapText f x)
  | .pair a b => .pair (mapText f a) (mapText f b)
  | v => v

abbrev realize (w : World) := mapText (value w)

def Rel (w : World) (x y : Val) : Prop := ∀ z : World, w <+: z → realize z y = x
def Rels (w : World) (xs ys : List Val) : Prop := ∀ z : World, w <+: z → ys.map (realize z) = xs

variable {w z : World} {x y : Val} {xs ys : List Val}

theorem Rel.mono (h : Rel w x y) (ext : w <+: z) : Rel z x y :=
  fun _ more => h _ (ext.trans more)

theorem Rels.mono (h : Rels w xs ys) (ext : w <+: z) : Rels z xs ys :=
  fun _ more => h _ (ext.trans more)

theorem Rel.here (h : Rel w x y) : realize w y = x := h w (prefix_refl _)
theorem Rels.here (h : Rels w xs ys) : ys.map (realize w) = xs := h w (prefix_refl _)

theorem Rel.cons (h : Rel w x y) (hs : Rels w xs ys) : Rels w (x::xs) (y::ys) := by
  intro u ext
  rw [List.map_cons, h u ext, hs u ext]

@[simp] theorem realize_literal (z : World) (v : Val) : realize z (mapText literal v) = v := by
  induction v <;> simp_all [realize,mapText]

theorem Rel.literal (w : World) (v : Val) : Rel w v (mapText Strings.literal v) :=
  fun _ _ => realize_literal _ _

theorem Rel.read (w : World) (text : String) :
    Rel (w ++ [text]) (.str text) (.str (variableText w.length)) := by
  intro z ext
  obtain ⟨more, rfl⟩ := ext
  simp [realize,mapText,List.append_assoc]

end Risp.HandlerGroup.Strings
