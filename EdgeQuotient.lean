import FilteredEdge
namespace R6.EdgeQuotient
open SerrePage FilteredEdge
noncomputable section
variable {k U W A : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [AddCommGroup A] [Module k A]
    {P : (n : ℕ) → Page k n}
    {D : U →ₗ[k] W} {L : Submodule k U} {F : ℕ → Submodule k W}
    (B : Submodule k (LinearMap.ker D))
    (res : U →ₗ[k] A) (kills : ∀ x ∈ B, res x.val = 0)

/-- Restriction on cohomology, with B the submodule of boundaries in cycles.
Only the values of res on cochains representing second-page classes matter. -/
def edge : ((LinearMap.ker D) ⧸ B) →ₗ[k] A :=
  B.liftQ (res.comp (LinearMap.ker D).subtype) (fun x hx => LinearMap.mem_ker.mpr (kills x hx))

theorem surjective (C : Comparison P D L F) (zero : ∀ n, (P n).d = 0)
    (bounded : ∃ N, F N = ⊥) (vanish : L ≤ LinearMap.ker res)
    (start : ∀ a, ∃ x, D x ∈ F 0 ∧ res x = a) :
    Function.Surjective (edge B res kills) := by
  intro a
  obtain ⟨x,hx,ha⟩ := start a
  obtain ⟨z,hz,hc⟩ := FilteredEdge.lift C zero bounded x hx
  have eq := LinearMap.mem_ker.mp (vanish hz)
  rw [map_sub,sub_eq_zero] at eq
  exact ⟨B.mkQ ⟨z,LinearMap.mem_ker.mpr hc⟩,eq.symm.trans ha⟩
end
end R6.EdgeQuotient
