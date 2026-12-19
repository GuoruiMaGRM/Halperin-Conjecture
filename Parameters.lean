import Nakayama
namespace R6.Parameters
open IsLocalRing
variable {A V : Type} [CommRing A] [CommRing V] [IsDomain V] [IsLocalRing V]

theorem inject [Nontrivial A] (φ : Polynomial A →+* V) (nz : φ Polynomial.X ≠ 0)
    (zero : residue V (φ Polynomial.X) = 0)
    (coeff : Function.Injective ((residue V).comp (φ.comp Polynomial.C))) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro f
  induction f using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h f ih =>
    intro e
    have van : f.coeff 0 = 0 := by
      obtain ⟨g,hg⟩ := (show Polynomial.X ∣ f - Polynomial.C (f.coeff 0) from Polynomial.X_dvd_sub_C)
      have h := congrArg (fun z => residue V (φ z)) hg
      simp only [map_sub,map_mul,zero,zero_mul,e,map_zero] at h
      apply coeff
      rw [map_zero]
      exact (sub_eq_zero.mp h).symm
    obtain ⟨g,rfl⟩ := Polynomial.X_dvd_iff.mpr van
    by_cases hg : g = 0
    · rw [hg,mul_zero]
    have smaller : g.natDegree < (Polynomial.X*g).natDegree := by
      rw [Polynomial.natDegree_X_mul hg]
      exact Nat.lt_succ_self _
    rw [map_mul] at e
    rw [ih g smaller ((mul_eq_zero.mp e).resolve_left nz),mul_zero]

open MvPolynomial
variable {k I : Type} [Field k] [Algebra k V]

noncomputable section
def params (π : V) (t : I → V) : Option I → V
  | none => π
  | some i => t i

omit [IsDomain V] [IsLocalRing V] in
theorem constEval (π : V) (t : I → V) (p : MvPolynomial I k) :
    aeval (params π t) ((optionEquivLeft k I).symm (Polynomial.C p)) = aeval t p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← optionEquivLeft_C,AlgEquiv.symm_apply_apply,aeval_C,aeval_C]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mul_X p i ih =>
    rw [map_mul,map_mul,map_mul,map_mul,ih,← optionEquivLeft_X_some,
      AlgEquiv.symm_apply_apply,aeval_X,aeval_X]
    rfl

theorem full (π : V) (t : I → V) (nz : π ≠ 0) (zero : residue V π = 0)
    (h : Function.Injective ((residue V).comp (aeval t : MvPolynomial I k →ₐ[k] V).toRingHom)) :
    Function.Injective (aeval (params π t) : MvPolynomial (Option I) k →ₐ[k] V) := by
  let φ := (aeval (params π t)).toRingHom.comp (optionEquivLeft k I).symm.toRingEquiv.toRingHom
  have e : φ Polynomial.X = π := by
    change aeval _ ((optionEquivLeft k I).symm Polynomial.X) = π
    rw [← optionEquivLeft_X_none, AlgEquiv.symm_apply_apply,aeval_X]
    rfl
  have inj : Function.Injective φ := by
    apply inject φ (by rwa [e]) (by rwa [e])
    intro x y xy
    apply h
    change residue V (aeval _ ((optionEquivLeft k I).symm (Polynomial.C x))) =
      residue V (aeval _ ((optionEquivLeft k I).symm (Polynomial.C y))) at xy
    rw [constEval,constEval] at xy
    exact xy
  intro x y xy
  apply (optionEquivLeft k I).injective
  apply inj
  change aeval _ ((optionEquivLeft k I).symm _) = aeval _ ((optionEquivLeft k I).symm _)
  rw [AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply]
  exact xy
end
end R6.Parameters
