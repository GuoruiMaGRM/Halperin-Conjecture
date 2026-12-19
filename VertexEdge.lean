import SecondLinear
namespace R6.VertexEdge
open FirstCoefficients SecondLinear FilteredPage FilteredPassage ScalarRows CanonicalEdge
noncomputable section
variable {k C A I : Type} [Field k] [Ring C] [Algebra k C] [CommRing A] [Algebra k A]
    [Fintype I] [DecidableEq I] {S : Data k C} {R : Rows k} {e : Basis I k A}
    (F : First S R e) (J : Connected R)

def restrict : Coh S →ₗ[k] A := (fibre F J).symm.toLinearMap.comp (edge S)

theorem constant (v : A) :
    fibre F J v = passage S 1 0 (pureCycle F 0 (oneZ R) v) := by
  have he : degreeZero R J 1 = oneH R := by change (1:k) • oneH R = _; rw [one_smul]
  simp only [fibre,LinearEquiv.trans_apply,TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul,he,LinearEquiv.refl_apply]
  exact FirstCoefficients.compute F 0 (oneZ R) v

def leading (z : LinearMap.ker S.D) : R.X 0 → A :=
  (F.L 0).symm (toK S 1 0 (closed S z)).val

theorem evaluate (z : LinearMap.ker S.D) (t : R.X 0) :
    leading F z t = restrict F J ((exacts S).mkQ z) := by
  let v := restrict F J ((exacts S).mkQ z)
  have h : fibre F J v = cl S 2 0 (closed S z) :=
    (fibre F J).apply_symm_apply (edge S ((exacts S).mkQ z))
  rw [constant] at h
  have hz := EdgeCriterion.injective S 1 (by decide) (h.trans (representative S 1 0 (closed S z)).symm)
  unfold leading
  rw [← hz]
  change (F.L 0).symm (F.L 0 (ConstantCup.coeff (oneZ R).val v)) t = v
  rw [LinearEquiv.symm_apply_apply]
  exact one_smul k v

theorem identifies (t : R.X 0) (i : Coh S →ₗ[k] A)
    (h : ∀ z, i ((exacts S).mkQ z) = leading F z t) :
    i = restrict F J := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (exacts S).mkQ_surjective x
  exact (h z).trans (evaluate F J z t)
end
end R6.VertexEdge
