import MainB
import Mathlib.RingTheory.Jacobson.Ring
namespace R6.LargePrime

theorem integers : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hp
  by_cases h : P = ⊥
  · subst P
    apply le_bot_iff.mp
    intro x hx
    have e := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  letI := hp.isMaximal h
  exact Ideal.jacobson_eq_self_of_isMaximal

theorem positive (K : Type) [Field K] [Algebra.FiniteType ℤ K] : 0 < ringChar K := by
  letI := integers
  letI := finite_of_finite_type_of_isJacobsonRing ℤ K
  by_contra! h
  have ch := Nat.eq_zero_of_le_zero h
  have cp := ringChar.charP K
  rw [ch] at cp
  letI := CharP.charP_to_charZero K
  have inj : Function.Injective (algebraMap ℤ K) := by
    simpa using (Int.cast_injective (α:=K))
  have hf := isField_of_isIntegral_of_isField inj (Field.toIsField K)
  obtain ⟨b,hb⟩ := hf.mul_inv_cancel (show (2:ℤ) ≠ 0 by decide)
  omega

theorem detect {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] (n : ℕ) {x : R}
    (test : ∀ (K : Type) [Field K] (φ : R →+* K), n < ringChar K → φ x = 0) :
    x = 0 := by
  letI := integers
  letI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A:=ℤ)
  have t : (n.factorial : R)*x ∈ (⊥ : Ideal R).jacobson := by
    rw [Ideal.jacobson,Ideal.mem_sInf]
    intro M hm
    letI : M.IsMaximal := hm.2
    letI := Ideal.Quotient.field M
    letI := Algebra.FiniteType.quotient ℤ M
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_natCast]
    rcases lt_or_ge n (ringChar (R ⧸ M)) with lt|le
    · rw [test _ (Ideal.Quotient.mk M) lt,mul_zero]
    · rw [(ringChar.spec _ _).mpr (Nat.dvd_factorial (positive _) le),zero_mul]
  rw [← Ideal.radical_eq_jacobson,Ideal.radical_bot_of_noZeroDivisors,Ideal.mem_bot] at t
  exact (mul_eq_zero.mp t).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
end R6.LargePrime
