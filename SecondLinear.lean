import FirstCoefficients
import ColumnPassage
namespace R6.SecondLinear
open ScalarRows FirstCoefficients TensorProduct FilteredPage FilteredDGA PageProduct
open MultiplicativePage PageOperator
noncomputable section
variable {k C A B I : Type} [Field k] [Ring C] [Algebra k C] [CommRing A] [Algebra k A]
    [Ring B] [Algebra k B] [Fintype I] [DecidableEq I] {S : Data k C}
    {R : Rows k} {e : Basis I k A} (T : Base R B) (F : First S R e)

def total : B ⊗[k] A ≃ₗ[k] Total S 2 :=
  ((TensorProduct.congr T.sum.symm (LinearEquiv.refl k A)).trans
    (TensorProduct.directSumLeft k (HH R) A)).trans (DFinsupp.mapRange.linearEquiv (column F))

theorem evaluate (p : ℤ) (x : ScalarRows.Z R p) (v : A) :
    total T F (baseClass R T p x ⊗ₜ[k] v) = inc S 2 p (column F p (cls R p x ⊗ₜ[k] v)) := by
  simp only [total,baseClass,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply,TensorProduct.directSumLeft_tmul_lof]
  exact DFinsupp.mapRange_single (hf := fun i => (column F i).map_zero)

def fibre (J : Connected R) : A ≃ₗ[k] E S 2 0 :=
  ((TensorProduct.lid k A).symm.trans
    (TensorProduct.congr (degreeZero R J) (LinearEquiv.refl k A))).trans (column F 0)

theorem columnZero (J : Connected R) (x : A) :
    total T F (1 ⊗ₜ[k] x) = inc S 2 0 (fibre F J x) := by
  have h : baseClass R T 0 (oneZ R) = 1 := T.one
  rw [← h,evaluate]
  have he : degreeZero R J 1 = oneH R := by change (1:k) • oneH R = _; rw [one_smul]
  simp only [fibre,LinearEquiv.trans_apply,TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul,he,LinearEquiv.refl_apply]
  rfl

theorem generate {motive : B ⊗[k] A → Prop} (z : B ⊗[k] A)
    (zero : motive 0) (pure : ∀ p x v, motive (baseClass R T p x ⊗ₜ[k] v))
    (add : ∀ a b, motive a → motive b → motive (a+b)) : motive z := by
  induction z using TensorProduct.induction_on with
  | zero => exact zero
  | add a b ha hb => exact add _ _ ha hb
  | tmul b v =>
    induction b using ScalarRows.generate R T with
    | zero => rwa [zero_tmul]
    | pure p x => exact pure _ _ _
    | add x y hx hy => rw [add_tmul]; exact add _ _ hx hy
end
end R6.SecondLinear
