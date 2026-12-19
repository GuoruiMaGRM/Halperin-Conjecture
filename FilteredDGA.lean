import FilteredPassage
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Basic
namespace R6.FilteredDGA
open FilteredPage
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}

/-- Cochain identities used by the construction. No commutativity of C is required. -/
structure Model (S : Data k C) where
  sign : C →ₗ[k] C
  invol : ∀ x, sign (sign x) = x
  unit : sign 1 = 1
  skew : ∀ x, S.D (sign x) = -sign (S.D x)
  rule : ∀ x y, S.D (x*y) = S.D x*y + sign x*S.D y
  stable : ∀ p x, x ∈ S.F p → sign x ∈ S.F p
  mult : ∀ p q x y, x ∈ S.F p → y ∈ S.F q → x*y ∈ S.F (p+q)

variable (M : Model S) {p q r : ℤ}

include M in
theorem dOne : S.D 1 = 0 := by
  have t := M.rule 1 1
  rw [one_mul,mul_one,M.unit,one_mul] at t
  exact (add_eq_left.mp t.symm)

include M in
theorem product (x : Z S r p) (y : Z S r q) : x.val*y.val ∈ Z S r (p+q) := by
  refine ⟨M.mult _ _ _ _ x.property.1 y.property.1,?_⟩
  change S.D (x.val*y.val) ∈ S.F (p+q+r)
  rw [M.rule]
  apply Submodule.add_mem
  · rw [show p+q+r = (p+r)+q by omega]
    exact M.mult _ _ _ _ x.property.2 y.property.1
  · rw [add_assoc]
    exact M.mult _ _ _ _ (M.stable _ _ x.property.1) y.property.2

def times (x : Z S r p) (y : Z S r q) : Z S r (p+q) := ⟨_,product M x y⟩

theorem left (x : Z S r p) (y : Z S r q) (hx : cl S r p x = 0) :
    cl S r (p+q) (times M x y) = 0 := by
  obtain ⟨u,hu,he⟩ := (FilteredPage.trivial _ _ _ _).mp hx
  apply (FilteredPage.trivial _ _ _ _).mpr
  refine ⟨u*y.val,by rw [show p+q-r+1 = (p-r+1)+q by omega]; exact M.mult _ _ _ _ hu y.property.1,?_⟩
  change x.val*y.val - S.D (u*y.val) ∈ _
  rw [M.rule,← sub_sub,← sub_mul]
  apply Submodule.sub_mem
  · rw [show p+q+1 = (p+1)+q by omega]
    exact M.mult _ _ _ _ he y.property.1
  · rw [show p+q+1 = (p-r+1)+(q+r) by omega]
    exact M.mult _ _ _ _ (M.stable _ _ hu) y.property.2

theorem right (x : Z S r p) (y : Z S r q) (hy : cl S r q y = 0) :
    cl S r (p+q) (times M x y) = 0 := by
  obtain ⟨u,hu,he⟩ := (FilteredPage.trivial _ _ _ _).mp hy
  apply (FilteredPage.trivial _ _ _ _).mpr
  refine ⟨M.sign x.val*u,by rw [show p+q-r+1 = p+(q-r+1) by omega]; exact M.mult _ _ _ _ (M.stable _ _ x.property.1) hu,?_⟩
  change x.val*y.val - S.D (M.sign x.val*u) ∈ _
  rw [M.rule,M.invol,add_comm (S.D _ * u),← sub_sub,← mul_sub,M.skew,neg_mul,sub_neg_eq_add]
  apply Submodule.add_mem
  · rw [add_assoc]
    exact M.mult _ _ _ _ x.property.1 he
  · rw [show p+q+1 = (p+r)+(q-r+1) by omega]
    exact M.mult _ _ _ _ (M.stable _ _ x.property.2) hu
end
end R6.FilteredDGA
