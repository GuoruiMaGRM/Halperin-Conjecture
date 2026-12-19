import MultiplicativePage
namespace R6.ColumnPassage
open FilteredPage FilteredPassage FilteredDGA PageProduct PageOperator
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (r p q : ℤ)

theorem prod (x : K S r p) (y : K S r q) (z : K S r (p+q))
    (h : PageProduct.prod M r p q x.val y.val = z.val) :
    PageProduct.prod M (r+1) p q (passage S r p x) (passage S r q y) =
      passage S r (p+q) z := by
  obtain ⟨a,rfl⟩ := ontoK S r p x
  obtain ⟨b,rfl⟩ := ontoK S r q y
  have eq : toK S r (p+q) (times M a b) = z := Subtype.ext h
  rw [← eq,representative,representative,representative]
  rfl

theorem operator (L : Op S) (x y : K S r p) (h : act L r p x.val = y.val) :
    act L (r+1) p (passage S r p x) = passage S r p y := by
  obtain ⟨a,rfl⟩ := ontoK S r p x
  have eq : toK S r p (actZ L (r+1) p a) = y := Subtype.ext h
  rw [← eq,representative,representative]
  rfl

theorem incProd (x : E S r p) (y : E S r q) :
    PageProduct.mul M r (inc S r p x) (inc S r q y) =
      inc S r (p+q) (PageProduct.prod M r p q x y) := by
  obtain ⟨a,rfl⟩ := onto S r p x
  obtain ⟨b,rfl⟩ := onto S r q y
  exact multiply M r p q a b

theorem incOp (G : Degrees S) (b : ℤ) (x : E S r p) :
    vert G r b (inc S r p x) = inc S r p (act (degree G (p+b)) r p x) := by
  obtain ⟨a,rfl⟩ := onto S r p x
  exact applyOp r p (fun i => degree G (i+b)) a
end
end R6.ColumnPassage
