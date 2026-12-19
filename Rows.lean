import Grading
namespace R6.Rows
open MvPolynomial Concrete Grading
variable {k σ : Type} [CommRing k] [Fintype σ] {w : σ → ℕ}
local notation "S" => MvPolynomial σ k
variable {J K : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {d q : ℕ}

omit [Fintype σ] in
theorem gradeAdd {a : ℤ} {x y : S ⧸ J} (hx : grade w J a x) (hy : grade w J a y) :
    grade w J a (x+y) := by
  by_cases neg : a < 0
  · simp only [grade,if_pos neg] at *
    rw [hx,hy,zero_add]
  simp only [grade,if_neg neg] at *
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨_,hu.add hv,map_add _ _ _⟩

theorem pairGrade (hf : IsWeightedHomogeneous w f d) (hq : 0 < q)
    (r : ℤ) (v : σ → S ⧸ J) (hv : ∀ i, grade w J ((q : ℤ)*w i-r) (v i)) :
    grade w J ((q : ℤ)*d-r) (pairing J q f v) := by
  classical
  unfold pairing
  suffices ∀ t : Finset σ, grade w J ((q : ℤ)*d-r)
      (∑ i ∈ t, Ideal.Quotient.mk J (pderiv i f)^q * v i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact gradeZero _ _ _
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    refine gradeAdd ?_ ih
    rcases derivative hf i with e | ⟨le,h⟩
    · rw [e,map_zero,zero_pow hq.ne',zero_mul]
      exact gradeZero _ _ _
    rw [← map_pow]
    have eq : (q : ℤ)*d-r = (q : ℤ)*w i-r + ((q • (d-w i) : ℕ) : ℤ) := by
      rw [smul_eq_mul,Nat.cast_mul,Nat.cast_sub le,mul_sub]
      omega
    rw [eq]
    exact gradeMul (h.pow q) _ _ (hv i)

theorem pairMap (inc : J ≤ K) (q : ℕ) (f : S) (u : σ → S ⧸ J) :
    pairing K q f (fun i => Ideal.Quotient.factor inc (u i)) =
    Ideal.Quotient.factor inc (pairing J q f u) := by
  simp only [pairing,map_sum,map_mul,map_pow,Ideal.Quotient.factor_mk]

theorem pairMul (q : ℕ) (f : S) (b : S ⧸ J) (u : σ → S ⧸ J) :
    pairing J q f (fun i => b*u i) = b * pairing J q f u := by
  unfold pairing
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pairSupport (hq : 0 < q) (bound : ∀ i ∈ f.vars, w i ≤ d)
    (u v : σ → S ⧸ J) (eq : ∀ i, (w i : ℤ) ≤ d → u i = v i) :
    pairing J q f u = pairing J q f v := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ f.vars
  · rw [eq i (by exact_mod_cast bound i hi)]
  rw [pderiv_eq_zero_of_not_mem_vars hi,map_zero,zero_pow hq.ne',zero_mul,zero_mul]
end R6.Rows
