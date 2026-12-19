import LengthSpan
namespace R6.BranchRank
noncomputable section
variable {P B V : Type} [CommRing P] [IsDomain P] [CommRing B] [CommRing V] [IsDomain V]
def Bound (ψ : P →+* V) (n : ℕ) : Prop :=
  ∀ (T : Type) [Fintype T] (y : T → V),
    (∀ c : T → P, (∑ i, ψ (c i)*y i) = 0 → ∀ i, c i = 0) → Fintype.card T ≤ n

theorem bound {I : Type} [Fintype I] (φ : P →+* B) (v : B →+* V) (b : I → B)
    (span : ∀ x : B, ∃ u : I → P, x = ∑ i, φ (u i)*b i)
    (frac : ∀ y : V, ∃ s x : B, v s ≠ 0 ∧ y*v s = v x) :
    Bound (v.comp φ) (Fintype.card I) := by
  classical
  intro T ft y ind
  choose s x ns eq using fun i => frac (y i)
  let d := ∏ i, v (s i)
  have nd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ns i
  let z := fun i => x i * ∏ j ∈ Finset.univ.erase i, s j
  have ez (i) : v (z i) = y i*d := by
    unfold z d
    rw [map_mul,map_prod,← eq,mul_assoc,Finset.mul_prod_erase _ (fun j => v (s j)) (Finset.mem_univ i)]
  choose u hu using fun i => span (z i)
  have li : LinearIndependent P u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply ind
    have zero : ∑ i, φ (c i)*z i = 0 := by
      simp only [hu,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have h := congrFun hc j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
      simp only [← Finset.sum_mul,← map_mul,← map_sum,h,map_zero,zero_mul]
    apply mul_right_cancel₀ nd
    rw [zero_mul,Finset.sum_mul]
    simpa only [map_sum,map_mul,ez,map_zero,RingHom.comp_apply,mul_assoc] using
      congrArg v zero
  exact (Pi.basisFun P I).card_le_card_of_linearIndependent li
end
end R6.BranchRank
