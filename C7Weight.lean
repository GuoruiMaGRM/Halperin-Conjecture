import Mathlib.Tactic.LinearCombination
import LengthFormula
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
namespace R6.C7
open Polynomial LengthFormula
noncomputable section
variable {σ I : Type} [Fintype σ] [Fintype I]
theorem geomMoment (d : σ → ℕ) (pos : ∀ i, 0 < d i) :
    2 * (derivative (geom d)).eval 1 =
    (geom d).eval 1 * ((∑ i, (d i : ℤ)) - Fintype.card σ) := by
  classical
  let g := fun i => ∑ j ∈ Finset.range (d i), (X : Polynomial ℤ)^j
  have single (i) : 2 * (derivative (g i)).eval 1 = (g i).eval 1 * ((d i : ℤ)-1) := by
    simp only [g,map_sum,derivative_X_pow,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have eq := congrArg (Nat.cast : ℕ → ℤ) (Finset.sum_range_id_mul_two (d i))
    rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_sub (pos i),Nat.cast_one,Nat.cast_ofNat] at eq
    rw [mul_comm]
    exact eq
  suffices ∀ s : Finset σ, 2 * (derivative (∏ i ∈ s, g i)).eval 1 =
      (∏ i ∈ s, g i).eval 1 * ((∑ i ∈ s, (d i : ℤ)) - s.card) by
    simpa only [Finset.card_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,
      Finset.sum_insert hi,Finset.card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    linear_combination (∏ j ∈ s, g j).eval 1 * single i + (g i).eval 1 * ih

theorem signedWeights {k : Type} [Field k] {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
    (hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (b : I → MvPolynomial σ k) (a : I → ℕ)
    (hb : ∀ i, MvPolynomial.IsWeightedHomogeneous w (b i) (a i))
    (e : Basis I k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
    (eq : ∀ i, Ideal.Quotient.mk _ (b i) = e i) :
    2 * (∑ i, a i) + Fintype.card I * (∑ i, w i) = Fintype.card I * (∑ i, d i) := by
  let H := ∑ i, (X : Polynomial ℤ)^(a i)
  letI := Module.Finite.of_basis e
  have iden := cancel H w d (by
    rw [← HilbertBasis.polynomial (HilbertProduct.stable hom) b a hb e eq]
    exact HilbertProduct.formula hom wp pos inferInstance)
  have hd := geomMoment d pos
  rw [← iden,derivative_mul,eval_add,eval_mul,eval_mul,eval_mul] at hd
  have nz : (geom w).eval 1 ≠ 0 := by
    rw [value]
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (wp i).ne')
  have h : 2 * (derivative H).eval 1 = H.eval 1 * ((∑ i, (d i : ℤ)) - ∑ i, (w i : ℤ)) := by
    apply mul_right_cancel₀ nz
    linear_combination hd - H.eval 1 * geomMoment w wp
  simp [H,eval_finset_sum,derivative_X_pow] at h
  have hh : 2 * (∑ i, a i) + Fintype.card I * (∑ i, w i) = Fintype.card I * (∑ i, d i) := by
    rw [mul_sub] at h
    exact_mod_cast (eq_sub_iff_add_eq.mp h)
  exact hh

theorem weights {k : Type} [Field k] {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
    (hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (b : I → MvPolynomial σ k) (a : I → ℕ)
    (hb : ∀ i, MvPolynomial.IsWeightedHomogeneous w (b i) (a i))
    (e : Basis I k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
    (eq : ∀ i, Ideal.Quotient.mk _ (b i) = e i) :
    2 * (∑ i, a i) = Fintype.card I * ((∑ i, d i) - ∑ i, w i) := by
  have hh := signedWeights hom wp pos b a hb e eq
  rw [Nat.mul_sub,← hh,Nat.add_sub_cancel]
end
end R6.C7
