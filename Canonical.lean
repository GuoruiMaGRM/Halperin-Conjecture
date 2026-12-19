import LocalDomain
namespace R6.Canonical
open TwoStep ReducedFibre
noncomputable section
variable {B : Type} [CommRing B] {h : B} (D : Pair B h)
abbrev V (M : MaximalSpectrum (closure D)) := Localization.AtPrime M.asIdeal
variable (M : MaximalSpectrum (closure D))
instance domain : IsDomain (V D M) := LocalDomain.atMaximal D M

def intoN : B →+* closure D := (algebraMap D.R (closure D)).comp (algebraMap B D.R)
def intoE : B →+* D.E := (red D).comp (incl D)
def intoV : B →+* V D M := (algebraMap (closure D) (V D M)).comp (intoN D)

theorem nonzero : intoV D M h ≠ 0 :=
  nonZeroDivisors.ne_zero
    (show intoV D M h ∈ nonZeroDivisors (V D M) from
      IsLocalization.nonZeroDivisors_le_comap M.asIdeal.primeCompl (V D M)
        (parameterRegular D (closure D)))

abbrev K := FractionRing (V D M)
def along : closure D →+* K D M :=
  (algebraMap (V D M) (K D M)).comp (algebraMap (closure D) (V D M))

theorem unit : IsUnit (along D M (parameter D (closure D))) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (V D M) (K D M))).mpr
    (nonzero D M))

def projection : D.E →+* K D M :=
  letI := invertible D (closure D)
  IsLocalization.Away.lift (parameter D (closure D)) (g:=along D M) (unit D M)

theorem restrict (x : closure D) : projection D M x = along D M x := by
  letI := invertible D (closure D)
  exact IsLocalization.Away.lift_eq (S:=D.E) (parameter D (closure D)) (g:=along D M) (unit D M) x

theorem agree (x : B) :
    projection D M (intoE D x) = algebraMap (V D M) (K D M) (intoV D M x) :=
  restrict D M (intoN D x)

variable (k : Type) [Field k] [Algebra k B]
def algE : Algebra k D.E := ((intoE D).comp (algebraMap k B)).toAlgebra
def algV : Algebra k (V D M) := ((intoV D M).comp (algebraMap k B)).toAlgebra

theorem localized {R L : Type} [CommRing R] [CommRing L] [Algebra k R] [Algebra R L]
    [Algebra.EssFiniteType k R] (W : Submonoid R) [IsLocalization W L] :
    letI : Algebra k L := ((algebraMap R L).comp (algebraMap k R)).toAlgebra
    Algebra.EssFiniteType k L := by
  letI : Algebra k L := ((algebraMap R L).comp (algebraMap k R)).toAlgebra
  letI : IsScalarTower k R L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.EssFiniteType R L := Algebra.EssFiniteType.of_isLocalization _ W
  exact Algebra.EssFiniteType.comp k R L

theorem essentiallyFinite [Algebra.EssFiniteType k B] [Module.Finite D.R (closure D)] :
    letI := algV D M k
    Algebra.EssFiniteType k (V D M) := by
  letI : Algebra k D.R := ((algebraMap B D.R).comp (algebraMap k B)).toAlgebra
  letI : IsScalarTower k B D.R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.EssFiniteType B D.R := Algebra.EssFiniteType.of_isLocalization D.R D.U
  letI : Algebra.EssFiniteType k D.R := Algebra.EssFiniteType.comp k B D.R
  letI : Algebra k (closure D) := ((intoN D).comp (algebraMap k B)).toAlgebra
  letI : IsScalarTower k D.R (closure D) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.EssFiniteType k (closure D) := Algebra.EssFiniteType.comp k D.R (closure D)
  exact localized k (L:=V D M) M.asIdeal.primeCompl
end
end R6.Canonical
