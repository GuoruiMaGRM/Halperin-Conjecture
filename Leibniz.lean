import Concrete
noncomputable section
namespace R6.Leibniz
open MvPolynomial
variable {k σ : Type} [CommRing k] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable (J : Ideal (MvPolynomial σ k)) (D : Derivation k (MvPolynomial σ k ⧸ J) (MvPolynomial σ k ⧸ J))

theorem chain (f : S) :
    D (Ideal.Quotient.mk J f) =
      ∑ i : σ, Ideal.Quotient.mk J (pderiv i f) * D (Ideal.Quotient.mk J (X i)) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h : Ideal.Quotient.mk J (C c) = algebraMap k (S ⧸ J) c :=
      (Ideal.Quotient.mkₐ k J).commutes c
    simp [h, D.map_algebraMap]
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_mul, Finset.sum_add_distrib]
  | mul_X x i hx =>
    rw [map_mul, D.leibniz, hx, smul_eq_mul, smul_eq_mul]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    have h : (∑ j, Ideal.Quotient.mk J x * Ideal.Quotient.mk J (pderiv j (X i)) *
        D (Ideal.Quotient.mk J (X j))) =
        Ideal.Quotient.mk J x * D (Ideal.Quotient.mk J (X i)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ ne
        rw [pderiv_X_of_ne ne.symm, map_zero, mul_zero, zero_mul]
      · simp
    rw [h, add_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, mul_comm (Ideal.Quotient.mk J (X i))]

theorem relations (y : σ → S)
    (hy : ∀ i, Ideal.Quotient.mk J (y i) = D (Ideal.Quotient.mk J (X i)))
    (f : S) (hf : f ∈ J) : (∑ i : σ, pderiv i f * y i) ∈ J := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simp only [map_sum, map_mul, hy, ← chain J D f, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

theorem vanish (h : ∀ i : σ, D (Ideal.Quotient.mk J (X i)) = 0) : D = 0 := by
  apply DFunLike.ext
  intro v
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [chain]
  simp [h]

theorem nonzeroColumn (nz : D ≠ 0) (y : σ → S)
    (hy : ∀ i, Ideal.Quotient.mk J (y i) = D (Ideal.Quotient.mk J (X i))) :
    ¬ ∀ i, y i ∈ J := by
  intro all
  apply nz
  apply vanish
  intro i
  rw [← hy, Ideal.Quotient.eq_zero_iff_mem]
  exact all i
end R6.Leibniz
