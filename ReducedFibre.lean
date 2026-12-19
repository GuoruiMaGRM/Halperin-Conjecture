import TwoStep
namespace R6.ReducedFibre
open TwoStep
noncomputable section
variable {B : Type} [CommRing B] {h : B} (D : Pair B h)

abbrev closure := integralClosure D.R D.E

def package (N : Subalgebra D.R D.E) [Module.Finite D.R N] :
    Stage.Rings B D.T D.E h where
  R := D.R
  U := D.U
  alg := D.alg
  loc := D.loc
  frame := D.frame
  invert := D.invert
  red := red D
  onto := Ideal.Quotient.mk_surjective
  ker := Ideal.mk_ker
  N := N.toSubring
  sub := fun y hy => N.algebraMap_mem ⟨y,hy⟩
  algN := inferInstanceAs (Algebra D.R N)
  compat := fun _ => rfl
  finite := inferInstanceAs (Module.Finite D.R N)

theorem artinian : IsArtinianRing D.T := by
  exact GenericFinite.generic (package D ⊥)

theorem reducedArtinian : IsArtinianRing D.E := by
  letI := artinian D
  exact Ideal.Quotient.mk_surjective.isArtinianRing (f := red D)

theorem unit : IsUnit (red D (incl D h)) :=
  (IsLocalization.Away.algebraMap_isUnit (S:=D.T) (algebraMap B D.R h)).map (red D)

variable (N : Subalgebra D.R D.E)
def parameter : N := algebraMap D.R N (algebraMap B D.R h)

theorem invertible : IsLocalization.Away (parameter D N) D.E := by
  refine IsLocalization.Away.mk (parameter D N) (S:=D.E) (show IsUnit (algebraMap N D.E (parameter D N)) from unit D) ?_ ?_
  · intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n,y,eq⟩ := IsLocalization.Away.surj (algebraMap B D.R h) x
    refine ⟨n,algebraMap D.R N y,?_⟩
    have e := congrArg (red D) eq
    rw [map_mul,map_pow] at e
    exact e
  · intro a b eq
    exact ⟨0,by rw [show a = b from Subtype.ext eq]⟩

theorem parameterRegular : parameter D N ∈ nonZeroDivisors N := by
  intro y e
  apply Subtype.ext
  apply (unit D).mul_right_cancel
  rw [Subalgebra.coe_zero,zero_mul]
  exact congrArg Subtype.val e

theorem reducedSubring : IsReduced N := by
  letI := TwoStep.reduced D
  constructor
  intro x hx
  apply Subtype.ext
  exact (hx.map N.val).eq_zero
end
end R6.ReducedFibre
