import SecondProduct
import SecondVertical
namespace R6.FirstModel
open TensorProduct ConstantCochains ConstantCup ScalarRows FirstCoefficients FilteredPage
open FilteredPassage FilteredDGA PageOperator
noncomputable section
variable {k C A I : Type} [Field k] [Ring C] [Algebra k C] [CommRing A] [Algebra k A]
    {S : Data k C} {R : Rows k} {M : FilteredDGA.Model S} {G : Degrees S}
    {W : ℤ → Submodule k A}

/-- Cochain tests in the first page. No choice of basis occurs in these data. -/
structure Model (M : FilteredDGA.Model S) (G : Degrees S) (R : Rows k)
    (W : ℤ → Submodule k A) where
  L : ∀ p, (R.X p → A) ≃ₗ[k] E S 1 p
  out : ∀ p x v, outD S 1 p (L p (coeff x v)) = L (p+1) (coeff (R.b p x) v)
  prev : ∀ p x v, inD S 1 p (L (p-1) (coeff x v)) = L p (coeff (R.a p x) v)
  cup : ∀ p q x y, PageProduct.prod M 1 p q (L p x) (L q y) =
    L (p+q) (ConstantCup.cup (R.faces p q) x y)
  π : ℤ → A →ₗ[k] A
  range : ∀ b x, π b x ∈ W b
  fixes : ∀ b x, x ∈ W b → π b x = x
  action : ∀ p b x, act (degree G (p+b)) 1 p (L p x) = L p (fun t => π b (x t))

variable [Fintype I] [DecidableEq I] (e : Basis I k A)
set_option synthInstance.maxHeartbeats 80000 in
include e in
theorem generate {X : Type} {motive : (X → A) → Prop} (x : X → A)
    (zero : motive 0) (pure : ∀ (u : X → k) v, motive (coeff u v))
    (add : ∀ a b, motive a → motive b → motive (a+b)) : motive x := by
  obtain ⟨z,rfl⟩ := (ConstantCochains.compare e X).surjective x
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb
  | tmul x v => rw [ConstantCochains.evaluate]; exact pure x v

variable (D : Model M G R W)

def first : First S R e where
  L := D.L
  out := by
    intro p x
    induction x using generate e with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | pure u v => rw [ConstantCup.action,D.out]
  prev := by
    intro p x
    induction x using generate e with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | pure u v => rw [ConstantCup.action,D.prev]

def picks : SecondVertical.Picks G (first e D) W where
  π := D.π
  range := D.range
  fixes := D.fixes
  action := D.action

def chart {B : Type} [Ring B] [Algebra k B] (T : Base R B) (J : Connected R) :
    FibreColumn.Chart M G B W where
  e := SecondProduct.algebra T G (F := first e D) D.cup
  vertical := SecondVertical.vertical (picks e D) T
  fibre := SecondLinear.fibre (first e D) J
  column := SecondLinear.columnZero T (first e D) J
end
end R6.FirstModel
