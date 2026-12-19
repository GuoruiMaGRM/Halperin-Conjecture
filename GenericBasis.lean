import Nakayama
namespace R6.GenericBasis
open Algebra KaehlerDifferential
noncomputable section
variable {A V k K : Type} [CommRing A] [CommRing V] [Field k] [Field K]

-- The base maps injectively to the generic field. Its fraction field
-- is an intermediate field over which unramifiedness implies separability.
theorem etale [IsDomain A] [Algebra A K] [EssFiniteType A K] [FormallyUnramified A K]
    (inj : Function.Injective (algebraMap A K)) : FormallyEtale A K := by
  let F := FractionRing A
  letI : Algebra F K := (IsFractionRing.lift (K := FractionRing A) inj).toAlgebra
  letI : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap inj x).symm
  letI : EssFiniteType F K := EssFiniteType.of_comp A F K
  letI : FormallyUnramified F K := FormallyUnramified.of_comp A F K
  letI : Algebra.IsSeparable F K := FormallyUnramified.isSeparable F K
  letI : FormallyEtale F K := FormallyEtale.of_isSeparable F K
  letI : FormallyEtale A F := FormallyEtale.of_isLocalization (nonZeroDivisors A)
  exact FormallyEtale.comp A F K

variable {I : Type}
local notation "P" => MvPolynomial I k

theorem independent [Algebra k K] [Algebra (MvPolynomial I k) K]
    [IsScalarTower k (MvPolynomial I k) K] [FormallyEtale (MvPolynomial I k) K] :
    LinearIndependent K (fun i : I => D k K (algebraMap P K (MvPolynomial.X i))) := by
  let b := ((mvPolynomialBasis k I).baseChange K).map
    (tensorKaehlerEquivOfFormallyEtale k P K)
  have eq : (fun i : I => D k K (algebraMap P K (MvPolynomial.X i))) = ⇑b := by
    funext i
    have e : mvPolynomialBasis k I i = D k P (MvPolynomial.X i) := by
      apply (mvPolynomialBasis k I).repr.injective
      rw [Basis.repr_self,mvPolynomialBasis_repr_D_X]
    unfold b
    rw [Basis.map_apply,Basis.baseChange_apply,e,tensorKaehlerEquivOfFormallyEtale_apply,
      mapBaseChange_tmul,one_smul,map_D]
  rw [eq]
  exact b.linearIndependent

set_option maxHeartbeats 900000 in
theorem pullback {L : Type} [Field L] [IsDomain V] [Algebra V L] [IsFractionRing V L] [Algebra k L] [Algebra (MvPolynomial I k) L] [IsScalarTower k (MvPolynomial I k) L] [Algebra k V] [Algebra (MvPolynomial I k) V]
    [IsScalarTower k (MvPolynomial I k) V] [EssFiniteType (MvPolynomial I k) V]
    [IsScalarTower k V L] [IsScalarTower (MvPolynomial I k) V L] [FormallyUnramified (MvPolynomial I k) V] (inj : Function.Injective (algebraMap P V)) :
    ∃ b : Basis I V (KaehlerDifferential k V),
      ∀ i, D k V (algebraMap P V (MvPolynomial.X i)) = b i := by
  letI : EssFiniteType V L := EssFiniteType.of_isLocalization _ (nonZeroDivisors V)
  letI : FormallyUnramified V L := FormallyUnramified.of_isLocalization (nonZeroDivisors V)
  letI : FormallyUnramified P L := FormallyUnramified.comp P V L
  letI : EssFiniteType P L := EssFiniteType.comp P V L
  have hi : Function.Injective (algebraMap P L) := by
    rw [IsScalarTower.algebraMap_eq P V L]
    exact (IsFractionRing.injective V L).comp inj
  letI : FormallyEtale P L := etale hi
  have li : LinearIndependent V (fun i : I => D k V (algebraMap P V (MvPolynomial.X i))) := by
    apply LinearIndependent.of_comp (KaehlerDifferential.map k k V L)
    have l := (independent (k := k) (I := I) (K := L)).restrict_scalars' V
    simpa only [Function.comp_def,map_D,← IsScalarTower.algebraMap_apply P V L] using l
  have sp := (Nakayama.spanOfUnramified (I := I) (k := k) (B := V)).ge
  exact ⟨Basis.mk li sp, fun i => (Basis.mk_apply li sp i).symm⟩

theorem basis [IsDomain V] [Algebra k V] [Algebra (MvPolynomial I k) V]
    [IsScalarTower k (MvPolynomial I k) V] [EssFiniteType (MvPolynomial I k) V]
    [FormallyUnramified (MvPolynomial I k) V] (inj : Function.Injective (algebraMap P V)) :
    ∃ b : Basis I V (KaehlerDifferential k V),
      ∀ i, D k V (algebraMap P V (MvPolynomial.X i)) = b i :=
  pullback (L := FractionRing V) (k := k) (I := I) inj
end
end R6.GenericBasis
