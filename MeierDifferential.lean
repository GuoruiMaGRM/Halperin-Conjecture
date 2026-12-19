import SerrePage
import TensorSlice
namespace R6.MeierDifferential
open TensorProduct TensorSlice SerrePage
noncomputable section
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

def Rigid (G : ℤ → Submodule k A) : Prop :=
  ∀ s : ℤ, 0 < s → ∀ D : Derivation k A A,
    (∀ b x, x ∈ G b → D x ∈ G (b-s)) → D = 0

variable (B : Type) [Ring B] [Algebra k B] {n : ℕ}

/-- Tensor presentation of a page. The base need not be commutative or finite.
Only the fibre has trivial parity. -/
structure Chart (G : ℤ → Submodule k A) (P : Page k n) where
  e : B ⊗[k] A ≃ₐ[k] P.E
  vertical : ∀ b z, e z ∈ P.V b ↔ z ∈ layer B (G b)
  even : ∀ x : A, P.sign (e (1 ⊗ₜ[k] x)) = e (1 ⊗ₜ[k] x)

variable {B} {G : ℤ → Submodule k A} {P : Page k n} {Q : Page k (n+1)}

def advance (C : Chart B G P) (T : Passage P Q) (h : P.d = 0) : Chart B G Q where
  e := C.e.trans (nextEquiv T h)
  vertical := fun b z => (grading T h b (C.e z)).trans (C.vertical b z)
  even := fun x => T.parity (allCycles h (C.e (1 ⊗ₜ[k] x))) (C.even x)

variable (C : Chart B G P)
def delta : B ⊗[k] A →ₗ[k] B ⊗[k] A :=
  C.e.symm.toLinearEquiv.toLinearMap.comp (P.d.comp C.e.toLinearEquiv.toLinearMap)

theorem eval (z : B ⊗[k] A) : C.e (delta C z) = P.d (C.e z) :=
  C.e.apply_symm_apply _

theorem degree (b : ℤ) {z : B ⊗[k] A} (hz : z ∈ layer B (G b)) :
    delta C z ∈ layer B (G (b - (n+1 : ℤ))) := by
  rw [← C.vertical,eval]
  exact P.shift _ _ ((C.vertical _ _).mpr hz)

theorem product (x y : A) :
    delta C (1 ⊗ₜ[k] (x*y)) =
      delta C (1 ⊗ₜ[k] x) * (1 ⊗ₜ[k] y) + (1 ⊗ₜ[k] x) * delta C (1 ⊗ₜ[k] y) := by
  have h : (1:B) ⊗ₜ[k] (x*y) = (1 ⊗ₜ[k] x) * (1 ⊗ₜ[k] y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  apply C.e.injective
  rw [eval,h,map_mul,P.rule,C.even,map_add,map_mul,map_mul,eval,eval]

def contraction (l : B →ₗ[k] k) : Derivation k A A :=
  Derivation.mk' ((slice l).comp ((delta C).comp (TensorProduct.mk k B A 1))) (by
    intro x y
    change slice l (delta C (1 ⊗ₜ[k] (x*y))) =
      x * slice l (delta C (1 ⊗ₜ[k] y)) + y * slice l (delta C (1 ⊗ₜ[k] x))
    rw [product,map_add,TensorSlice.right,TensorSlice.left,add_comm,mul_comm _ y])

theorem restrictZero (rigid : Rigid G) (x : A) : delta C (1 ⊗ₜ[k] x) = 0 := by
  apply separate
  intro l
  have h : contraction C l = 0 :=
    rigid (n+1) (by omega) _ (fun b _ hx => project l (degree C b (member 1 hx)))
  exact DFunLike.congr_fun h x

theorem baseZero (unit : (1:A) ∈ G 0) (neg : ∀ b, b < 0 → G b = ⊥) (u : B) :
    delta C (u ⊗ₜ[k] 1) = 0 := by
  apply separate
  intro l
  have h := project l (degree C 0 (member u unit))
  rw [neg _ (by omega)] at h
  exact h

include C in
theorem zero (unit : (1:A) ∈ G 0) (neg : ∀ b, b < 0 → G b = ⊥) (rigid : Rigid G) :
    P.d = 0 := by
  ext x
  obtain ⟨z,rfl⟩ := C.e.surjective x
  change P.d (C.e z) = 0
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | tmul u x =>
    have eq : u ⊗ₜ[k] x = (u ⊗ₜ[k] 1) * (1 ⊗ₜ[k] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [eq,map_mul,P.rule,← eval,← eval,baseZero C unit neg,restrictZero C rigid,
      map_zero,zero_mul,mul_zero,zero_add]
end
end R6.MeierDifferential
