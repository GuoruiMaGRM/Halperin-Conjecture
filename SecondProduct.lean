import SecondLinear
namespace R6.SecondProduct
open ScalarRows FirstCoefficients TensorProduct FilteredPage FilteredDGA PageProduct
open MultiplicativePage PageOperator SecondLinear
noncomputable section
variable {k C A B I : Type} [Field k] [Ring C] [Algebra k C] [CommRing A] [Algebra k A]
    [Ring B] [Algebra k B] [Fintype I] [DecidableEq I] {S : Data k C}
    {R : Rows k} {e : Basis I k A} {F : First S R e} {M : Model S}

def Cup (M : Model S) (F : First S R e) : Prop :=
  ∀ p q x y, PageProduct.prod M 1 p q (F.L p x) (F.L q y) =
    F.L (p+q) (ConstantCup.cup (R.faces p q) x y)

variable (T : Base R B) (h : Cup M F)
include h

theorem pair (p q : ℤ) (x : ScalarRows.Z R p) (y : ScalarRows.Z R q) (v w : A) :
    PageProduct.prod M 2 p q (column F p (cls R p x ⊗ₜ[k] v))
      (column F q (cls R q y ⊗ₜ[k] w)) =
    column F (p+q) (cls R (p+q) (ScalarRows.times R p q x y) ⊗ₜ[k] (v*w)) := by
  rw [FirstCoefficients.compute,FirstCoefficients.compute,FirstCoefficients.compute]
  apply ColumnPassage.prod M 1 p q
  exact (h _ _ (ConstantCup.coeff x.val v) (ConstantCup.coeff y.val w)).trans
    (congrArg (F.L (p+q)) (ConstantCup.formula (R.faces p q) x.val y.val v w))

theorem multiply (x y : B ⊗[k] A) :
    total T F (x*y) = PageProduct.mul M 2 (total T F x) (total T F y) := by
  induction x using SecondLinear.generate T with
  | zero => simp
  | add a b ha hb => simp only [add_mul,map_add,LinearMap.add_apply,ha,hb]
  | pure p u v =>
    induction y using SecondLinear.generate T with
    | zero => simp
    | add a b ha hb => simp only [mul_add,map_add,ha,hb]
    | pure q z w =>
      have hb : baseClass R T p u * baseClass R T q z =
          baseClass R T (p+q) (ScalarRows.times R p q u z) := T.mul p q u z
      rw [Algebra.TensorProduct.tmul_mul_tmul,hb,evaluate,evaluate,evaluate,
          ColumnPassage.incProd,pair h]

theorem unit : total T F 1 = PageRing.unit M 2 := by
  obtain ⟨z,hz⟩ := (total T F).surjective (PageRing.unit M 2)
  have ht := multiply T h 1 z
  rw [one_mul,hz,PageRing.rightUnit] at ht
  exact ht.symm

def algebra (G : Degrees S) (h : Cup M F) : B ⊗[k] A ≃ₐ[k] (page M G 0).E :=
  AlgEquiv.ofLinearEquiv (total T F) (unit T h) (multiply T h)
end
end R6.SecondProduct
