import C7Weight
import C7Bound
namespace R6.C7
noncomputable section
variable {σ : Type} [Fintype σ]
open MvPolynomial
variable {k : Type} [Field k] {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
local notation "S" => MvPolynomial σ k
theorem socleInt (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f))) :
    (socle w d : ℤ) = ∑ i, ((d i : ℤ) - (w i : ℤ)) := by
  let J := Ideal.span (Set.range f)
  classical
  let O := (Finset.univ : Finset σ).toList
  have all (i) : i ∈ O := by simp [O]
  have proper : J ≠ ⊤ := by
    unfold J
    rw [← idealEq all]
    exact HomogeneousRegular.proper hom pos O
  letI : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial proper
  let H : Set (S ⧸ J) := {x | ∃ y : S, ∃ n, IsWeightedHomogeneous w y n ∧ Ideal.Quotient.mk J y = x}
  have sp : Submodule.span k H = ⊤ := by
    apply top_unique
    intro x topmem
    clear topmem
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using MvPolynomial.induction_on' with
    | monomial m c => exact Submodule.subset_span ⟨_,_,isWeightedHomogeneous_monomial w m c rfl,rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  obtain ⟨b,sub,s,li⟩ := exists_linearIndependent k H
  have top : Submodule.span k (Set.range (fun i : b => i.val)) = ⊤ := by
    rw [Subtype.range_coe,s,sp]
  letI := Module.Finite.finite_basis (Basis.mk li top.ge)
  letI := Fintype.ofFinite b
  choose e a he eq using fun i : b => (show ∃ y : S, ∃ n, IsWeightedHomogeneous w y n ∧
    Ideal.Quotient.mk J y = i.val from sub i.property)
  let E := Basis.mk li top.ge
  have m := signedWeights hom wp pos e a he E (fun i => by change Ideal.Quotient.mk J (e i) = E i; simp [E,eq])
  have nz : 0 < Fintype.card b := by
    rw [← Module.finrank_eq_card_basis E]
    exact Module.finrank_pos
  have le : (∑ i, w i) ≤ ∑ i, d i :=
    Nat.le_of_mul_le_mul_left (m ▸ Nat.le_add_left _ _) nz
  rw [socle,Int.ofNat_sub le,Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
end
end R6.C7
