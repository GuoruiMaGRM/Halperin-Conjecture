import ConstantCohomology
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
namespace R6.ConstantCup
open TensorProduct ConstantCochains ConstantCohomology
noncomputable section
variable {k A I X Y Z : Type} [Field k] [CommRing A] [Algebra k A]
    [Fintype I] [DecidableEq I] (e : Basis I k A)

/-- The two faces may be absent for a negative column. -/
def cup {R : Type} [Ring R] (faces : Z → Option (X × Y)) (x : X → R) (y : Y → R) (z : Z) : R :=
  match faces z with
  | none => 0
  | some (u,v) => x u * y v

def coeff (x : X → k) (a : A) : X → A := fun t => x t • a

theorem formula (faces : Z → Option (X × Y)) (x : X → k) (y : Y → k) (a b : A) :
    cup faces (coeff x a) (coeff y b) = coeff (cup faces x y) (a*b) := by
  funext t
  unfold coeff cup
  cases faces t with
  | none => exact (zero_smul k (a*b)).symm
  | some p => exact smul_mul_assoc _ _ _ |>.trans (by rw [mul_smul_comm,mul_smul])

theorem compareCup (faces : Z → Option (X × Y)) (x : X → k) (y : Y → k) (a b : A) :
    cup faces (ConstantCochains.compare e X (x ⊗ₜ[k] a))
      (ConstantCochains.compare e Y (y ⊗ₜ[k] b)) =
      ConstantCochains.compare e Z (cup faces x y ⊗ₜ[k] (a*b)) := by
  rw [evaluate,evaluate,evaluate]
  exact formula faces x y a b

def extend (d : (X → k) →ₗ[k] (Y → k)) : (X → A) →ₗ[k] (Y → A) :=
  (unpack e Y).symm.toLinearMap.comp
    ((LinearMap.pi fun i => d.comp (LinearMap.proj i)).comp (unpack e X).toLinearMap)

omit [DecidableEq I] in
theorem compatible (d : (X → k) →ₗ[k] (Y → k)) : Compatible e d (extend e d) := by
  intro x i
  simp [extend]

theorem action (d : (X → k) →ₗ[k] (Y → k)) (x : X → k) (v : A) :
    extend e d (coeff x v) = coeff (d x) v := by
  have h := natural e (compatible e d) (x ⊗ₜ[k] v)
  rw [evaluate,TensorProduct.map_tmul,evaluate] at h
  exact h

def cycle (d : (X → k) →ₗ[k] (Y → k)) (x : LinearMap.ker d) (v : A) :
    LinearMap.ker (extend e d) :=
  ⟨coeff x.val v,by
    rw [LinearMap.mem_ker,action,LinearMap.mem_ker.mp x.property]
    funext t
    exact zero_smul k v⟩

variable {R : Type} (a : (R → k) →ₗ[k] (X → k)) (b : (X → k) →ₗ[k] (Y → k))

def iso := ConstantCohomology.compare (compatible e a) (compatible e b)

theorem pure (x : LinearMap.ker b) (v : A) :
    iso e a b ((boundaries (extend e a) (extend e b)).mkQ (cycle e b x v)) =
      (boundaries a b).mkQ x ⊗ₜ[k] v := by
  apply (components e (H a b)).injective
  change components e (H a b) ((components e (H a b)).symm
    (classes a (compatible e b) (cycle e b x v))) = _
  rw [LinearEquiv.apply_symm_apply]
  funext i
  rw [component,← map_smul]
  apply congrArg (boundaries a b).mkQ
  apply Subtype.ext
  funext t
  change e.coord i (x.val t • v) = e.coord i v * x.val t
  rw [map_smul,smul_eq_mul,mul_comm]
end
end R6.ConstantCup
