import MultiplicativePage
namespace R6.GradedCutoff
open FilteredPage PageOperator CanonicalEdge
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (G : Degrees S)

/-- First-quadrant hypotheses on a cochain direct sum, not on pages. -/
structure Quadrant : Prop where
  finite : ∀ x, ∃ n : ℕ, ∑ i ∈ Finset.range (n+1), G.pick i x = x
  bottom : ∀ x, G.pick 0 (S.D x) = 0
  above : ∀ (i : ℕ) p x, (i:ℤ) < p → x ∈ S.F p → G.pick i x = 0

def cut (n : ℕ) : C →ₗ[k] C := ∑ i ∈ Finset.range (n+1), G.pick i

theorem applyCut (n : ℕ) (x : C) :
    cut G n x = ∑ i ∈ Finset.range (n+1), G.pick i x := by
  rw [cut,LinearMap.sum_apply]

variable (Q : Quadrant G)
include Q

theorem shift (n : ℕ) (x : C) : S.D (cut G n x) = cut G (n+1) (S.D x) := by
  rw [applyCut,applyCut,map_sum,Finset.sum_range_succ' (fun i : ℕ => G.pick i (S.D x)) (n+1),
    Nat.cast_zero,Q.bottom,add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [G.shift,Nat.cast_succ]

def truncation : EdgeCriterion.Truncation S where
  cut := cut G
  finite := by
    intro x
    obtain ⟨n,h⟩ := Q.finite x
    exact ⟨n,(applyCut G n x).trans h⟩
  keeps := by
    intro n y hy
    rw [applyCut]
    exact Submodule.sum_mem _ fun i _ => G.stable _ _ _ hy
  shift := shift G Q
  quadrant := by
    intro n y hy
    rw [applyCut]
    apply Finset.sum_eq_zero
    intro i hi
    exact Q.above i _ y (by have := Finset.mem_range.mp hi; omega) hy

theorem bounded : Bounded S := EdgeCriterion.bounded S (truncation G Q)
end
end R6.GradedCutoff
