import C7Stage
import Mathlib.RingTheory.Polynomial.UniqueFactorization
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
namespace R6.C7
open TwoStep ReducedFibre
variable {B : Type} [CommRing B] {h : B}
theorem first [IsDomain B] [IsIntegrallyClosed B] (D : Pair B h) : Conductor D 0 := by
  letI : IsDomain D.R := IsLocalization.isDomain_of_le_nonZeroDivisors B (Denominator.onRing D.frame)
  letI : IsIntegrallyClosed D.R := isIntegrallyClosed_of_isLocalization D.R D.U (Denominator.onRing D.frame)
  let t := algebraMap B D.R h
  have ht : t ∈ nonZeroDivisors D.R :=
    IsLocalization.nonZeroDivisors_le_comap D.U D.R (invertRegular D.frame)
  letI : IsDomain D.T := IsLocalization.isDomain_of_le_nonZeroDivisors D.R
    (Submonoid.powers_le.mpr ht)
  have inj : Function.Injective (red D) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact (mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)).eq_zero
  have inj' : Function.Injective (algebraMap D.R D.E) := inj.comp D.R.subtype_injective
  letI := artinian D
  have field := IsArtinianRing.isField_of_isDomain D.T
  letI : IsFractionRing D.R D.E :=
    { map_units' := fun s => by
        have ne : (s.val : D.T) ≠ 0 := fun e => nonZeroDivisors.ne_zero s.property (Subtype.ext e)
        obtain ⟨b,hb⟩ := field.mul_inv_cancel ne
        exact (isUnit_of_mul_eq_one _ _ hb).map (red D)
      surj' := fun z => by
        obtain ⟨n,y,hy,e⟩ := Stage.away (package D ⊥) z
        refine ⟨(⟨y,hy⟩,⟨t^n,pow_mem ht _⟩),?_⟩
        change z * algebraMap D.R D.E (t^n) = _
        rw [map_pow,mul_comm]
        exact e
      exists_of_eq := fun {_ _} e => ⟨1,by rw [inj' e]⟩ }
  intro x hx
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral D.R x from hx)
  exact ⟨y,y.property,by rw [pow_zero,one_mul]; exact hy.symm⟩

theorem start {k σ : Type} [Field k] (a : MvPolynomial σ k)
    (D : Pair (MvPolynomial σ k ⧸ Ideal.ofList []) (Ideal.Quotient.mk _ a)) : Conductor D 0 := by
  let J := Ideal.ofList ([] : List (MvPolynomial σ k))
  let f := Ideal.Quotient.mk J
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x e
    simpa [J] using Ideal.Quotient.eq_zero_iff_mem.mp e
  letI : Algebra (MvPolynomial σ k) (MvPolynomial σ k ⧸ J) := f.toAlgebra
  letI : IsLocalization (⊥ : Submonoid (MvPolynomial σ k)) (MvPolynomial σ k ⧸ J) :=
    { map_units' := fun s => by
        change IsUnit (f s.val)
        rw [show s.val = 1 from s.property,map_one]
        exact isUnit_one
      surj' := fun z => by
        obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨(x,1),by change _ * f 1 = f x; rw [map_one,mul_one]⟩
      exists_of_eq := fun {_ _} e => ⟨1,by rw [inj e]⟩ }
  letI : IsDomain (MvPolynomial σ k ⧸ J) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (MvPolynomial σ k) (M:=⊥) bot_le
  letI : IsIntegrallyClosed (MvPolynomial σ k ⧸ J) :=
    isIntegrallyClosed_of_isLocalization _ (⊥ : Submonoid (MvPolynomial σ k)) bot_le
  exact first D
end R6.C7
