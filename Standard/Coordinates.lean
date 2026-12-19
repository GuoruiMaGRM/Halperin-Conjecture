import Standard.Advance
import Mathlib.Algebra.DirectSum.Module
import SerrePage
noncomputable section
namespace Standard
namespace Filtration
variable {X B : TopCat.{0}} {p : C(X,B)} {x : X} {i j m n r : ℕ}
    {T : Type} [Ring T] [Algebra ℚ T]

abbrev sumPage (p : C(X,B)) (x : X) (r : ℕ) :=
  DirectSum (ℕ × ℕ) (fun d => E p x r d.1 d.2)
def inc (p : C(X,B)) (x : X) (r i m : ℕ) : E p x r i m →ₗ[ℚ] sumPage p x r :=
  DirectSum.lof ℚ (ℕ × ℕ) (fun d => E p x r d.1 d.2) (i,m)

structure Frame (p : C(X,B)) (x : X) (r : ℕ) (T : Type) [Ring T] [Algebra ℚ T] where
  put : ∀ i n, E p x r i n →ₗ[ℚ] T
  inj : ∀ i n, Function.Injective (put i n)
  prod : ∀ i j m n a b, put (i+j) (m+n) (mul p x r i j m n a b) = put i m a * put j n b
  extend : ∀ f : ∀ i n, E p x r i n →ₗ[ℚ] T, ∃ g : T →ₗ[ℚ] T, ∀ i n a, g (put i n a) = f i n a
  generate : ∀ P : T → Prop, P 0 → (∀ i n a, P (put i n a)) →
    (∀ a b, P a → P b → P (a+b)) → ∀ a, P a

namespace Frame
def fromSum (e : sumPage p x r ≃ₗ[ℚ] T)
    (h : ∀ i j m n a b, e (inc p x r (i+j) (m+n) (mul p x r i j m n a b)) =
      e (inc p x r i m a) * e (inc p x r j n b)) : Frame p x r T where
  put i n := e.toLinearMap.comp (inc p x r i n)
  prod := h
  inj := by
    intro i n
    apply e.injective.comp
    intro a b he
    have eq := congrArg (DirectSum.component ℚ (ℕ × ℕ) (fun d => E p x r d.1 d.2) (i,n)) he
    simpa [inc] using eq
  extend := by
    intro f
    let g : sumPage p x r →ₗ[ℚ] T := DirectSum.toModule ℚ _ _ (fun d => f d.1 d.2)
    refine ⟨g.comp e.symm.toLinearMap,?_⟩
    intro i n a
    change g (e.symm (e (inc p x r i n a))) = _
    rw [LinearEquiv.symm_apply_apply]
    unfold g inc
    rw [DirectSum.toModule_lof]
  generate := by
    intro P h0 ha hs z
    obtain ⟨y,rfl⟩ := e.surjective z
    refine DirectSum.induction_on y (by simpa) ?_ ?_
    · rintro ⟨i,n⟩ a
      exact ha i n a
    · intro a b u v
      rw [map_add]
      exact hs _ _ u v

variable (C : Frame p x r T)
def advance (h : ZeroAt p x r) : Frame p x (r+1) T where
  put i n := (C.put i n).comp (previous h i n).toLinearMap
  inj i n := (C.inj i n).comp (previous h i n).injective
  prod := by
    intro i j m n a b
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,backMul,C.prod]
  extend := by
    intro f
    obtain ⟨g,hg⟩ := C.extend (fun i n => (f i n).comp (previous h i n).symm.toLinearMap)
    refine ⟨g,?_⟩
    intro i n a
    simp [hg]
  generate := by
    intro P h0 ha hs
    apply C.generate P h0 _ hs
    intro i n v
    obtain ⟨a,rfl⟩ := (previous h i n).surjective v
    exact ha i n a

def op (hr : 2 ≤ r) : T →ₗ[ℚ] T :=
  (C.extend (fun i n => (C.put (i+r) (n+1)).comp (d (canonical p x) r i n hr))).choose

theorem opPut (hr : 2 ≤ r) (a : E p x r i n) :
    C.op hr (C.put i n a) = C.put (i+r) (n+1) (d (canonical p x) r i n hr a) :=
  (C.extend (fun i n => (C.put (i+r) (n+1)).comp (d (canonical p x) r i n hr))).choose_spec i n a

def sign : T →ₗ[ℚ] T := (C.extend (fun i n => ((-1:ℚ)^n) • C.put i n)).choose
theorem signPut (a : E p x r i n) :
    C.sign (C.put i n a) = (-1:ℚ)^n • C.put i n a :=
  (C.extend (fun i n => ((-1:ℚ)^n) • C.put i n)).choose_spec i n a

theorem square (hr : 2 ≤ r) : ∀ z, C.op hr (C.op hr z) = 0 := by
  apply C.generate
  · simp
  · intro i n a
    rw [opPut,opPut,pageSquared,map_zero]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,zero_add]

theorem rule (hr : 2 ≤ r) : ∀ a b, C.op hr (a*b) =
    C.op hr a * b + C.sign a * C.op hr b := by
  apply C.generate
  · simp
  · intro i m a
    apply C.generate
    · simp
    · intro j n b
      rw [← C.prod,opPut,pageRule C.put hr,C.prod,C.prod,opPut,opPut,signPut,smul_mul_assoc]
    · intro b c hb hc
      rw [mul_add,map_add,hb,hc,map_add,mul_add,mul_add,add_add_add_comm]
  · intro a b ha hb c
    rw [add_mul,map_add,ha,hb,map_add,map_add,add_mul,add_mul,add_add_add_comm]

theorem detect (hr : 2 ≤ r) (h : C.op hr = 0) : ZeroAt p x r := by
  intro i n a
  apply (exactClass p x (onCycles (canonical p x) r i n hr a)).mp
  change d (canonical p x) r i n hr (q p x _ _ _ a) = 0
  apply C.inj (i+r) (n+1)
  rw [← opPut,h,map_zero]
  rfl
end Frame
end Filtration
end Standard
