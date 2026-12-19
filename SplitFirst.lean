import FirstModel
namespace R6.SplitFirst
open FilteredPage FilteredDGA PageProduct PageOperator ConstantCup ScalarRows
noncomputable section
variable {k C A : Type} [Field k] [Ring C] [Algebra k C] [CommRing A] [Algebra k A]
    {S : Data k C} {R : Rows k} {M : Model S} {G : Degrees S}
    {W : ℤ → Submodule k A}

/-- Tests on scalar cochains and constant fibre elements in the first page. -/
structure Split (M : Model S) (G : Degrees S) (R : Rows k) (W : ℤ → Submodule k A) where
  L : ∀ p, (R.X p → A) ≃ₗ[k] E S 1 p
  base : ∀ p, (R.X p → k) → Total S 1
  fibre : A → Total S 1
  expand : ∀ p x v, inc S 1 p (L p (coeff x v)) = PageProduct.mul M 1 (base p x) (fibre v)
  scalar : ∀ p q x y, PageProduct.mul M 1 (base p x) (base q y) =
    base (p+q) (cup (R.faces p q) x y)
  constant : ∀ u v, PageProduct.mul M 1 (fibre u) (fibre v) = fibre (u*v)
  commute : ∀ p x v, PageProduct.mul M 1 (fibre v) (base p x) =
    PageProduct.mul M 1 (base p x) (fibre v)
  closed : ∀ v, diff S 1 (fibre v) = 0
  out : ∀ p x, diff S 1 (base p x) = base (p+1) (R.b p x)
  prev : ∀ p x, diff S 1 (base (p-1) x) = base p (R.a p x)
  π : ℤ → A →ₗ[k] A
  range : ∀ b x, π b x ∈ W b
  fixes : ∀ b x, x ∈ W b → π b x = x
  pick : ∀ p b x v, vert G 1 b (PageProduct.mul M 1 (base p x) (fibre v)) =
    PageProduct.mul M 1 (base p x) (fibre (π b v))

variable (D : Split M G R W)

theorem inject (S : Data k C) (p : ℤ) : Function.Injective (inc S 1 p) :=
  Function.LeftInverse.injective (g := proj S 1 p)
    (fun x => DirectSum.of_eq_same (β := E S 1) p x)

theorem pure (p q : ℤ) (x : R.X p → k) (y : R.X q → k) (u v : A) :
    PageProduct.prod M 1 p q (D.L p (coeff x u)) (D.L q (coeff y v)) =
      D.L (p+q) (cup (R.faces p q) (coeff x u) (coeff y v)) := by
  apply inject S (p+q)
  rw [← ColumnPassage.incProd,formula,D.expand,D.expand,D.expand,
    PageRing.assoc,← PageRing.assoc M 1 (D.fibre u),D.commute,
    PageRing.assoc M 1 (D.base q y),D.constant,← PageRing.assoc,D.scalar]

theorem differential (p q : ℤ) (h : q = p+1) (x : R.X p → k) (y : R.X q → k)
    (hx : diff S 1 (D.base p x) = D.base q y) (v : A) :
    d S h (D.L p (coeff x v)) = D.L q (coeff y v) := by
  subst q
  apply inject S (p+1)
  have he (z : E S 1 p) : diff S 1 (inc S 1 p z) = inc S 1 (p+1) (d S rfl z) := by
    obtain ⟨u,rfl⟩ := FilteredPage.onto S 1 p z
    exact onAtom _ _ u
  rw [← he,D.expand,D.expand,MultiplicativePage.leibniz,D.closed,map_zero,add_zero,hx]

theorem pick (p b : ℤ) (x : R.X p → k) (v : A) :
    act (degree G (p+b)) 1 p (D.L p (coeff x v)) =
      D.L p (fun t => D.π b (coeff x v t)) := by
  apply inject S p
  have h : (fun t => D.π b (coeff x v t)) = coeff x (D.π b v) := by
    funext t
    exact map_smul _ _ _
  rw [← ColumnPassage.incOp,h,D.expand,D.expand,D.pick]

theorem cupAdd {X Y Z : Type} (f : Z → Option (X × Y)) (x y : X → A) (z : Y → A) :
    cup f (x+y) z = cup f x z + cup f y z := by
  funext t
  simp only [Pi.add_apply,cup]
  cases f t <;> simp [add_mul]

theorem addCup {X Y Z : Type} (f : Z → Option (X × Y)) (x : X → A) (y z : Y → A) :
    cup f x (y+z) = cup f x y + cup f x z := by
  funext t
  simp only [Pi.add_apply,cup]
  cases f t <;> simp [mul_add]

variable [Module.Finite k A]
theorem allCup (p q : ℤ) (x : R.X p → A) (y : R.X q → A) :
    PageProduct.prod M 1 p q (D.L p x) (D.L q y) = D.L (p+q) (cup (R.faces p q) x y) := by
  induction x using FirstModel.generate (Module.finBasis k A) with
  | zero =>
    have h : cup (R.faces p q) (0 : R.X p → A) y = 0 := by
      funext t; unfold cup; cases R.faces p q t <;> simp
    simp [h]
  | add a b ha hb => rw [cupAdd,map_add,map_add,map_add,LinearMap.add_apply,ha,hb]
  | pure a u =>
    induction y using FirstModel.generate (Module.finBasis k A) with
    | zero =>
      have h : cup (R.faces p q) (coeff a u) (0 : R.X q → A) = 0 := by
        funext t; unfold cup; cases R.faces p q t <;> simp
      simp [h]
    | add c d hc hd => rw [addCup,map_add,map_add,map_add,hc,hd]
    | pure c v => exact pure D p q a c u v

def model : FirstModel.Model M G R W where
  L := D.L
  out := fun p x v => differential D p (p+1) rfl x _ (D.out p x) v
  prev := fun p x v => differential D (p-1) p (sub_add_cancel p 1).symm x _ (D.prev p x) v
  cup := allCup D
  π := D.π
  range := D.range
  fixes := D.fixes
  action := by
    intro p b x
    induction x using FirstModel.generate (Module.finBasis k A) with
    | zero => simp; exact (map_zero (D.L p)).symm
    | pure a v => exact pick D p b a v
    | add a c ha hc =>
      have h : (fun t => D.π b ((a+c) t)) = (fun t => D.π b (a t)) + (fun t => D.π b (c t)) := by
        funext t; simp
      rw [h,map_add,map_add,map_add,ha,hc]
end
end R6.SplitFirst
