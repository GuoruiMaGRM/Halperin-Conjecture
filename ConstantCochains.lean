import Statements
import Mathlib.LinearAlgebra.TensorProduct.Pi
namespace R6.ConstantCochains
open TensorProduct
noncomputable section
variable {k V I S T : Type} [Field k] [AddCommGroup V] [Module k V]
    [Fintype I] [DecidableEq I] (e : Basis I k V)

def components (M : Type) [AddCommGroup M] [Module k M] : M ⊗[k] V ≃ₗ[k] (I → M) :=
  (TensorProduct.congr (LinearEquiv.refl k M) e.equivFun).trans
    (TensorProduct.piScalarRight k k M I)

theorem component {M : Type} [AddCommGroup M] [Module k M] (x : M) (y : V) (i : I) :
    components e M (x ⊗ₜ[k] y) i = e.coord i y • x := by
  simp [components,Basis.equivFun_apply]

def unpack (S : Type) : (S → V) ≃ₗ[k] (I → S → k) where
  toFun x i s := e.equivFun (x s) i
  invFun u s := e.equivFun.symm (fun i => u i s)
  left_inv x := by funext s; exact e.equivFun.symm_apply_apply (x s)
  right_inv u := by
    funext i s
    exact congrFun (e.equivFun.apply_symm_apply (fun j => u j s)) i
  map_add' := by intro x y; funext i s; simp
  map_smul' := by intro r x; funext i s; simp

def compare (S : Type) : (S → k) ⊗[k] V ≃ₗ[k] (S → V) :=
  (components e (S → k)).trans (unpack e S).symm

theorem evaluate (x : S → k) (v : V) :
    compare e S (x ⊗ₜ[k] v) = fun s => x s • v := by
  apply (unpack e S).injective
  rw [compare,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  funext i s
  rw [component]
  change e.coord i v * x s = e.coord i (x s • v)
  rw [map_smul,smul_eq_mul,mul_comm]

def Compatible (δ : (S → k) →ₗ[k] (T → k)) (D : (S → V) →ₗ[k] (T → V)) : Prop :=
  ∀ x i, unpack e T (D x) i = δ (unpack e S x i)

theorem natural {δ : (S → k) →ₗ[k] (T → k)} {D : (S → V) →ₗ[k] (T → V)}
    (h : Compatible e δ D) (z : (S → k) ⊗[k] V) :
    D (compare e S z) = compare e T (TensorProduct.map δ LinearMap.id z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x v =>
    apply (unpack e T).injective
    funext i
    rw [h,TensorProduct.map_tmul]
    simp only [compare,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,component,
      map_smul,LinearMap.id_apply]

omit [DecidableEq I] in
theorem alternating {J : Type} [Fintype J] (face : J → T → S) (a : J → k)
    {δ : (S → k) →ₗ[k] (T → k)} {D : (S → V) →ₗ[k] (T → V)}
    (ds : ∀ x t, δ x t = ∑ j, a j * x (face j t))
    (dv : ∀ x t, D x t = ∑ j, a j • x (face j t)) : Compatible e δ D := by
  intro x i
  funext t
  rw [ds]
  change e.coord i (D x t) = ∑ j, a j * e.coord i (x (face j t))
  rw [dv,map_sum]
  simp only [map_smul,smul_eq_mul]
end
end R6.ConstantCochains
