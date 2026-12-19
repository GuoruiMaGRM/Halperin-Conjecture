import PageOperator
import FilteredMeier
namespace R6.MultiplicativePage
open FilteredPage FilteredDGA PageProduct PageRing PageOperator SerrePage FilteredMeier
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (G : Degrees S) (r : ℤ)

theorem atomSum {p q t : ℤ} {x : Z S r p} {y : Z S r q} {z : Z S r t}
    (h : q = p) (g : t = p) (e : x.val = y.val + z.val) :
    atom S r p x = atom S r q y + atom S r t z := by
  subst q t
  rw [← map_add]
  exact congrArg _ (Subtype.ext e)

theorem leibniz (x y : Total S r) : diff S r (PageProduct.mul M r x y) =
    PageProduct.mul M r (diff S r x) y + PageProduct.mul M r (PageOperator.sign r M x) (diff S r y) := by
  induction x using atoms with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]; abel
  | pure p u =>
    induction y using atoms with
    | zero => simp
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]; abel
    | pure q v =>
      unfold PageOperator.sign
      rw [multiply,onAtom,onAtom,onAtom,applyOp,multiply,multiply]
      exact atomSum r (by omega) (by omega) (M.rule u.val v.val)

theorem signOne : PageOperator.sign r M (unit M r) = unit M r := by
  unfold PageOperator.sign PageRing.unit
  rw [applyOp]
  exact congrArg _ (Subtype.ext M.unit)

def vertical (G : Degrees S) (r b : ℤ) : Submodule k (Total S r) :=
  LinearMap.ker (vert G r b - LinearMap.id)

theorem fixed (b : ℤ) (x : Total S r) : x ∈ vertical G r b ↔ vert G r b x = x := by
  rw [vertical,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

def page (M : Model S) (G : Degrees S) (n : ℕ) : Page k n where
  E := Total S (height n)
  ring := PageRing.ring M (height n)
  alg := PageRing.algebra M (height n)
  V := vertical G (height n)
  d := diff S (height n)
  sign := PageOperator.sign (height n) M
  sign_one := signOne M _
  square := PageOperator.square S _
  rule := leibniz M _
  shift := by
    intro b x hx
    apply (fixed G _ _ _).mpr
    rw [← PageOperator.shift _ G b _ (by rw [FilteredMeier.index]; omega), (fixed G _ _ _).mp hx]

theorem component (p q : ℤ) (h : q = p+r) (x : Total S r) :
    proj S r q (diff S r x) = d S h (proj S r p x) := by
  subst q
  induction x using atoms with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | pure i u =>
    rw [onAtom]
    by_cases e : i = p
    · subst i
      unfold proj atom inc
      rw [LinearMap.comp_apply,DirectSum.component.of,LinearMap.comp_apply,DirectSum.component.of]
      simp only [dif_pos rfl]
      rfl
    · unfold proj atom inc
      rw [LinearMap.comp_apply,DirectSum.component.of,dif_neg (show i+r ≠ p+r by omega),
        LinearMap.comp_apply,DirectSum.component.of,dif_neg e,map_zero]

def columns (n : ℕ) : FilteredColumns.Columns S (height n) (page M G n) where
  inc := inc S (height n)
  proj := proj S (height n)
  same := fun p x => DirectSum.of_eq_same (β := E S (height n)) p x
  other := fun p q h x => DirectSum.of_eq_of_ne (β := E S (height n)) q p x h.symm
  finite := by
    classical
    intro x
    change Total S (height n) at x
    exact ⟨DFinsupp.support x,DirectSum.sum_support_of x⟩
  action := by
    intro p q h x
    subst q
    change diff S (height n) (inc S (height n) p x) = _
    unfold diff inc
    rw [DirectSum.toModule_lof]
    rfl
  component := component (height n)
end
end R6.MultiplicativePage
