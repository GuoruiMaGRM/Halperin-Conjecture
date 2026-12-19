import PageProduct
namespace R6.PageRing
open FilteredPage FilteredDGA PageProduct
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (r : ℤ)

theorem atoms {S : Data k C} {r : ℤ} {motive : Total S r → Prop} (x : Total S r)
    (zero : motive 0) (pure : ∀ p u, motive (atom S r p u))
    (add : ∀ a b, motive a → motive b → motive (a+b)) : motive x :=
  PageProduct.induction S r motive zero pure add x

def unitZ : Z S r 0 := ⟨1,by rw [S.full]; exact Submodule.mem_top,by
  change S.D 1 ∈ S.F (0+r)
  rw [dOne M]
  exact zero_mem _⟩

def unit := atom S r 0 (unitZ M r)

theorem assoc (x y z : Total S r) :
    mul M r (mul M r x y) z = mul M r x (mul M r y z) := by
  induction x using atoms with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | pure p u =>
    induction y using atoms with
    | zero => simp
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | pure q v =>
      induction z using atoms with
      | zero => simp
      | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
      | pure t w =>
        rw [multiply,multiply,multiply,multiply]
        exact eqAtom (add_assoc _ _ _) (mul_assoc u.val v.val w.val)

theorem leftUnit (x : Total S r) : mul M r (unit M r) x = x := by
  induction x using atoms with
  | zero => simp
  | add a b ha hb => rw [map_add,ha,hb]
  | pure p u =>
    rw [unit,multiply]
    exact eqAtom (zero_add _) (one_mul u.val)

theorem rightUnit (x : Total S r) : mul M r x (unit M r) = x := by
  induction x using atoms with
  | zero => simp
  | add a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb]
  | pure p u =>
    rw [unit,multiply]
    exact eqAtom (add_zero _) (mul_one u.val)

def ring : Ring (Total S r) where
  __ := inferInstanceAs (AddCommGroup (Total S r))
  mul := fun x y => mul M r x y
  one := unit M r
  mul_assoc := assoc M r
  one_mul := leftUnit M r
  mul_one := rightUnit M r
  left_distrib := fun a b c => map_add (mul M r a) b c
  right_distrib := fun a b c => by exact DFunLike.congr_fun (map_add (mul M r) a b) c
  zero_mul := fun c => DFunLike.congr_fun (map_zero (mul M r)) c
  mul_zero := fun a => map_zero (mul M r a)

def algebra : letI := ring M r; Algebra k (Total S r) := by
  letI := ring M r
  exact Algebra.ofModule (fun a x y => DFunLike.congr_fun (map_smul (mul M r) a x) y)
    (fun a x y => map_smul (mul M r x) a y)
end
end R6.PageRing
