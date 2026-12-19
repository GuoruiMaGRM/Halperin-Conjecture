import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Canonical
import Mathlib.RingTheory.Localization.Integral
namespace R6.Normal
open Polynomial TwoStep ReducedFibre Canonical
noncomputable section
theorem descend {N E V K : Type} [CommRing N] [CommRing E] [CommRing V] [Field K]
    [Algebra N E] [Algebra N V] [Algebra V K] [IsFractionRing V K]
    (W : Submonoid N) [IsLocalization W V] (ρ : E →+* K) (onto : Function.Surjective ρ)
    (compat : ∀ n, ρ (algebraMap N E n) = algebraMap V K (algebraMap N V n))
    (kill : ∀ y, ρ y = 0 → ∃ t : W, algebraMap N E t.val * y = 0)
    (normal : ∀ z : E, IsIntegral N z → ∃ a, algebraMap N E a = z) :
    IsIntegrallyClosed V := by
  letI : Algebra N K := ((algebraMap V K).comp (algebraMap N V)).toAlgebra
  letI : IsScalarTower N V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  obtain ⟨s,hs⟩ := hx.exists_multiple_integral_of_isLocalization W x
  obtain ⟨z,hz⟩ := onto (s.val • x)
  change IsIntegral N (s.val • x) at hs
  rw [← hz] at hs
  obtain ⟨p,hp,he⟩ := hs
  have hy : ρ (aeval z p) = 0 := by
    rw [aeval_def,hom_eval₂,show ρ.comp (algebraMap N E) = algebraMap N K from RingHom.ext compat]
    exact he
  obtain ⟨t,ht⟩ := kill _ hy
  have hi := isIntegral_leadingCoeff_smul (C t.val * p) z (by rw [map_mul,aeval_C]; exact ht)
  rw [leadingCoeff_mul_monic hp,leadingCoeff_C,Algebra.smul_def] at hi
  obtain ⟨a,ha⟩ := normal _ hi
  obtain ⟨u,hu⟩ := IsLocalization.map_units V (t*s)
  refine ⟨↑u⁻¹ * algebraMap N V a,?_⟩
  have h := congrArg ρ ha
  rw [compat,map_mul,compat,hz,Algebra.smul_def] at h
  rw [map_mul,h,← mul_assoc,← mul_assoc,← map_mul]
  change algebraMap V K (↑u⁻¹ * algebraMap N V t.val) * algebraMap V K (algebraMap N V s.val) * x = x
  rw [← map_mul,mul_assoc,← map_mul,← show ↑u = algebraMap N V (t.val*s.val) from hu,
    Units.inv_mul,map_one,one_mul]

variable {B : Type} [CommRing B] {h : B} (D : Pair B h) (M : MaximalSpectrum (closure D))

theorem image {E : Type} [CommRing E] [IsArtinianRing E] {K V : Type} [Field K] [CommRing V] [Algebra V K]
    (W : Submonoid V) [IsLocalization W K] {N : Type} [CommRing N] [Algebra N E] (M : MaximalSpectrum N)
    [Algebra N V] [IsLocalization.AtPrime V M.asIdeal] (ρ : E →+* K)
    (compat : ∀ z : N, ρ (algebraMap N E z) = algebraMap V K (algebraMap N V z)) :
    Function.Surjective ρ := by
  have incl (y : V) : algebraMap V K y ∈ ρ.range := by
    obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj M.asIdeal.primeCompl y
    have nz := ((IsLocalization.map_units V s).map (algebraMap V K)).ne_zero
    have eq := congrArg (algebraMap V K) e
    rw [map_mul] at eq
    rw [(eq_div_iff nz).mpr eq]
    exact Components.divide ρ ⟨_,compat a⟩ ⟨_,compat s.val⟩ nz
  intro x
  obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj W x
  have nz := (IsLocalization.map_units K s).ne_zero
  rw [(eq_div_iff nz).mpr e]
  exact Components.divide ρ (incl _) (incl _) nz

theorem onto : Function.Surjective (projection D M) := by
  letI := reducedArtinian D
  exact image (V:=V D M) (nonZeroDivisors (V D M)) M (projection D M) (restrict D M)

theorem closed : IsIntegrallyClosed (V D M) := by
  letI := invertible D (closure D)
  refine descend (V:=V D M) M.asIdeal.primeCompl (projection D M) (onto D M) (restrict D M) ?_ ?_
  · intro y hy
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (parameter D (closure D)) y
    have e : algebraMap (closure D) (V D M) a = 0 := by
      apply IsFractionRing.injective (V D M) (K D M)
      rw [map_zero]
      change along D M a = 0
      rw [← restrict]
      change projection D M (algebraMap (closure D) D.E a) = 0
      rw [← ha,map_mul,hy,zero_mul]
    rw [← map_zero (algebraMap (closure D) (V D M)),
      IsLocalization.eq_iff_exists M.asIdeal.primeCompl (V D M)] at e
    obtain ⟨s,hs⟩ := e
    refine ⟨s,((IsLocalization.Away.algebraMap_isUnit (S:=D.E)
      (parameter D (closure D))).pow n).mul_right_cancel ?_⟩
    rw [zero_mul,mul_assoc,ha,← map_mul,hs,mul_zero,map_zero]
  · intro z hz
    exact ⟨⟨z,isIntegral_trans (R:=D.R) z hz⟩,rfl⟩
end
end R6.Normal
