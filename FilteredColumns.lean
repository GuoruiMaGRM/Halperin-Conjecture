import EdgeCriterion
import Meier
namespace R6.FilteredColumns
open FilteredPage FilteredPassage SerrePage
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C] {n : ℕ}
    (S : Data k C) (r : ℤ) (P : Page k n)

/-- Direct sum coordinates for the total page and its differential. -/
structure Columns where
  inc : ∀ p, E S r p →ₗ[k] P.E
  proj : ∀ p, P.E →ₗ[k] E S r p
  same : ∀ p x, proj p (inc p x) = x
  other : ∀ p q, p ≠ q → ∀ x, proj p (inc q x) = 0
  finite : ∀ x, ∃ s : Finset ℤ, ∑ p ∈ s, inc p (proj p x) = x
  action : ∀ p q (h : q = p+r) x, P.d (inc p x) = inc q (d S h x)
  component : ∀ p q (h : q = p+r) x, proj q (P.d x) = d S h (proj p x)

variable {S r P} (U : Columns S r P)

theorem detect (x : P.E) (h : ∀ p, U.proj p x = 0) : x = 0 := by
  obtain ⟨s,hs⟩ := U.finite x
  exact hs.symm.trans (Finset.sum_eq_zero fun p _ => by rw [h,map_zero])

include U in
theorem columnZero (zero : P.d = 0) (p : ℤ) : outD S r p = 0 := by
  apply LinearMap.ext; intro x
  have h := U.component p (p+r) rfl (U.inc p x)
  rw [U.same,zero,LinearMap.zero_apply,map_zero] at h
  exact h.symm

def project (p : ℤ) (z : cycles P) : K S r p :=
  ⟨U.proj p z.val,by
    apply LinearMap.mem_ker.mpr
    rw [outD,← U.component,show P.d z.val = 0 from z.property,map_zero]⟩

def embed (p : ℤ) (z : K S r p) : cycles P :=
  ⟨U.inc p z.val,by
    change P.d _ = 0
    rw [U.action p (p+r) rfl,show d S (show p+r = p+r from rfl) z.val = 0 from
      LinearMap.mem_ker.mp z.property,map_zero]⟩

variable {Q : Page k (n+1)} (V : Columns S (r+1) Q)
    (f : cycles P →ₐ[k] Q.E)
    (compat : ∀ p z, V.proj p (f z) = passage S r p (project U p z))
include U V compat

theorem onColumn (p : ℤ) (z : K S r p) :
    f (embed U p z) = V.inc p (passage S r p z) := by
  apply sub_eq_zero.mp
  apply detect V
  intro q
  rw [map_sub,compat]
  by_cases h : q = p
  · subst q
    rw [V.same,show project U p (embed U p z) = z from Subtype.ext (U.same p _),sub_self]
  · rw [V.other q p h,show project U q (embed U p z) = 0 from
      Subtype.ext (U.other q p h _),map_zero,sub_zero]

theorem ontoTotal : Function.Surjective f := by
  intro y
  obtain ⟨s,hs⟩ := V.finite y
  choose z hz using fun p => surj S r p (V.proj p y)
  refine ⟨∑ p ∈ s, embed U p (z p),?_⟩
  rw [map_sum]
  exact Eq.trans (Finset.sum_congr rfl fun p _ => by
    rw [onColumn U V f compat,hz]) hs

theorem kernelTotal (z : cycles P) : f z = 0 ↔ ∃ x, P.d x = z.val := by
  constructor
  · intro h
    have b (p : ℤ) : ∃ y, inD S r p y = U.proj p z.val := by
      apply (boundary S r p (project U p z)).mp
      rw [← compat,h,map_zero]
    choose y hy using b
    obtain ⟨s,hs⟩ := U.finite z.val
    refine ⟨∑ p ∈ s, U.inc (p-r) (y p),?_⟩
    rw [map_sum]
    exact Eq.trans (Finset.sum_congr rfl fun p _ => by
      rw [U.action (p-r) p (sub_add_cancel p r).symm,← hy p]) hs
  · rintro ⟨x,hx⟩
    apply detect V
    intro p
    rw [compat,boundary]
    refine ⟨U.proj (p-r) x,?_⟩
    change inD S r p _ = U.proj p z.val
    rw [← hx,U.component (p-r) p (sub_add_cancel p r).symm]

def assemble
    (graded : ∀ b y, y ∈ Q.V b ↔ ∃ z : cycles P, z.val ∈ P.V b ∧ f z = y)
    (parity : ∀ z : cycles P, P.sign z.val = z.val → Q.sign (f z) = f z) :
    Passage P Q where
  cls := f
  onto := ontoTotal U V f compat
  kernel := kernelTotal U V f compat
  graded := graded
  parity := parity
end
end R6.FilteredColumns
