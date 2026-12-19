import Concrete
namespace R6.Grading
open MvPolynomial Concrete
variable {k σ : Type} [CommRing k] {w : σ → ℕ}
local notation "S" => MvPolynomial σ k
variable {J K : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {d : ℕ}

theorem gradeZero (J : Ideal S) (w : σ → ℕ) (a : ℤ) : grade w J a 0 := by
  unfold grade
  split
  · rfl
  · exact ⟨0,isWeightedHomogeneous_zero _ _ _,map_zero _⟩

theorem gradeMul (hf : IsWeightedHomogeneous w f d) (a : ℤ) (x : S ⧸ J)
    (hx : grade w J a x) : grade w J (a+d) (Ideal.Quotient.mk J f * x) := by
  by_cases neg : a < 0
  · rw [grade,if_pos neg] at hx
    rw [hx,mul_zero]
    exact gradeZero _ _ _
  rw [grade,if_neg neg] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  rw [grade,if_neg (by omega),← map_mul]
  exact ⟨_,by rw [show (a+(d:ℤ)).toNat = d + a.toNat by omega]; exact hf.mul hp,rfl⟩

theorem gradeMap (inc : J ≤ K) (a : ℤ) (x : S ⧸ J) (hx : grade w J a x) :
    grade w K a (Ideal.Quotient.factor inc x) := by
  unfold grade at *
  split at hx
  · simp [*,hx]
  · obtain ⟨z,hz,rfl⟩ := hx
    rw [if_neg (by assumption),Ideal.Quotient.factor_mk]
    exact ⟨z,hz,rfl⟩

theorem projMap (inc : J ≤ K) (sj : Stable w J) (sk : Stable w K)
    (a : ℤ) (x : S ⧸ J) :
    proj w K a (Ideal.Quotient.factor inc x) = Ideal.Quotient.factor inc (proj w J a x) := by
  by_cases neg : a < 0
  · simp [proj,neg]
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [projMk sj _ (by omega), Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,projMk sk _ (by omega)]

theorem componentMul (hf : IsWeightedHomogeneous w f d) (a : ℕ) (p : S) :
    weightedHomogeneousComponent w a (f*p) =
      if a < d then 0 else f * weightedHomogeneousComponent w (a-d) p := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
    rw [mul_add,map_add,hp,hr,map_add,mul_add]
    split <;> simp
  | monomial e c =>
    have hg := isWeightedHomogeneous_monomial w e c rfl
    have hh := hf.mul hg
    by_cases lt : a < d
    · rw [if_pos lt,hh.weightedHomogeneousComponent_ne _ (by omega)]
    rw [if_neg lt]
    by_cases eq : a = d + Finsupp.weight w e
    · rw [eq, Nat.add_sub_cancel_left, hh.weightedHomogeneousComponent_same,
        hg.weightedHomogeneousComponent_same]
    rw [hh.weightedHomogeneousComponent_ne _ eq,
      hg.weightedHomogeneousComponent_ne _ (by omega),mul_zero]

theorem projMul (st : Stable w J) (hf : IsWeightedHomogeneous w f d)
    (a : ℤ) (x : S ⧸ J) :
    proj w J a (Ideal.Quotient.mk J f * x) =
      Ideal.Quotient.mk J f * proj w J (a-d) x := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases neg : a < 0
  · simp [proj,neg,show a-(d:ℤ) < 0 by omega]
  rw [← map_mul,projMk st _ (by omega),componentMul hf]
  by_cases lt : a.toNat < d
  · simp [lt,proj,show a-(d:ℤ) < 0 by omega]
  rw [if_neg lt,map_mul,projMk st _ (by omega),show (a-(d:ℤ)).toNat = a.toNat-d by omega]

theorem derivative (hf : IsWeightedHomogeneous w f d) (i : σ) :
    pderiv i f = 0 ∨ (w i ≤ d ∧ IsWeightedHomogeneous w (pderiv i f) (d-w i)) := by
  classical
  have h : ∀ e ∈ f.support, e i ≠ 0 →
      Finsupp.weight w (e - Finsupp.single i 1) + w i = d := by
    intro e he hn
    have hle : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.mpr (by omega)
    have v := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le hle)
    rw [map_add,Finsupp.weight_single,one_smul,hf (mem_support_iff.mp he)] at v
    exact v
  rw [f.as_sum,map_sum]
  by_cases bound : w i ≤ d
  · refine .inr ⟨bound,IsWeightedHomogeneous.sum _ _ _ ?_⟩
    intro e he
    rw [pderiv_monomial]
    by_cases zero : e i = 0
    · rw [zero,Nat.cast_zero,mul_zero,map_zero]
      exact isWeightedHomogeneous_zero _ _ _
    apply isWeightedHomogeneous_monomial
    have := h e he zero
    omega
  · left
    apply Finset.sum_eq_zero
    intro e he
    have zero : e i = 0 := by
      by_contra nz
      have := h e he nz
      omega
    rw [pderiv_monomial,zero,Nat.cast_zero,mul_zero,map_zero]

end R6.Grading
