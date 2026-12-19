import Parameters
import GenericBasis
namespace R6.LocalBasis
open Algebra IsLocalRing MvPolynomial KaehlerDifferential
noncomputable section
variable {R F : Type} [CommRing R] [IsDomain R] [Field F]

def Separable {ρ : R →+* F} (inj : Function.Injective ρ) : Prop :=
  letI : Algebra (FractionRing R) F := (IsFractionRing.lift (K := FractionRing R) inj).toAlgebra
  Algebra.IsSeparable (FractionRing R) F

theorem resUnramified [Algebra R F] (inj : Function.Injective (algebraMap R F))
    (sep : Separable inj) : FormallyUnramified R F := by
  letI : Algebra (FractionRing R) F := (IsFractionRing.lift (K := FractionRing R) inj).toAlgebra
  letI : IsScalarTower R (FractionRing R) F := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap inj x).symm
  letI : Algebra.IsSeparable (FractionRing R) F := sep
  letI : FormallyUnramified (FractionRing R) F := FormallyUnramified.of_isSeparable _ _
  letI : FormallyUnramified R (FractionRing R) :=
    FormallyUnramified.of_isLocalization (nonZeroDivisors R)
  exact FormallyUnramified.comp R (FractionRing R) F

variable {I V : Type} [CommRing V] [IsLocalRing V]
def resMap (k : Type) [Field k] [Algebra k V] (t : I → V) : MvPolynomial I k →+* ResidueField V :=
  (residue V).comp (aeval t : MvPolynomial I k →ₐ[k] V).toRingHom

variable {k : Type} [Field k] [Algebra k V] [IsDomain V] [EssFiniteType k V]

set_option maxHeartbeats 800000 in
theorem localBasis (π : V) (t : I → V) (nz : π ≠ 0)
    (mx : maximalIdeal V = Ideal.span {π}) (inj : Function.Injective (resMap k t))
    (sep : Separable inj) : ∃ b : Basis (Option I) V (KaehlerDifferential k V),
      ∀ i, D k V (Parameters.params π t i) = b i := by
  let B := MvPolynomial I k
  let A := MvPolynomial (Option I) k
  letI : Algebra B A := (rename (some : I → Option I) : B →ₐ[k] A).toRingHom.toAlgebra
  let φ : A →ₐ[k] V := aeval (Parameters.params π t)
  letI : Algebra A V := φ.toRingHom.toAlgebra
  letI : IsScalarTower k A V := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  letI : Algebra B (ResidueField V) := (resMap k t).toAlgebra
  letI : Algebra A (ResidueField V) := ((residue V).comp (algebraMap A V)).toAlgebra
  letI : IsScalarTower A V (ResidueField V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower B A (ResidueField V) := IsScalarTower.of_algebraMap_eq (by
    intro x
    change residue V (aeval t x) = residue V (aeval (Parameters.params π t) (rename some x))
    rw [aeval_rename]
    rfl)
  letI : FormallyUnramified B (ResidueField V) := resUnramified (R:=B) (F:=ResidueField V) inj sep
  letI : FormallyUnramified A (ResidueField V) := FormallyUnramified.of_comp B A (ResidueField V)
  letI : EssFiniteType A V := EssFiniteType.of_comp k A V
  have evalX (i : Option I) : algebraMap A V (X i) = Parameters.params π t i := MvPolynomial.aeval_X _ _
  have ex : algebraMap A V (X none) = π := evalX none
  letI : FormallyUnramified A V := Nakayama.unramified (X none : A) (V:=V) (by rw [ex,mx])
  have zero : residue V π = 0 := (residue_eq_zero_iff _).mpr (by
    rw [mx]; exact Ideal.mem_span_singleton_self _)
  have fi : Function.Injective (algebraMap A V) := Parameters.full π t nz zero inj
  obtain ⟨b,hb⟩ := GenericBasis.basis (I := Option I) (k:=k) fi
  exact ⟨b,fun i => by rw [← evalX]; exact hb i⟩
end
end R6.LocalBasis
