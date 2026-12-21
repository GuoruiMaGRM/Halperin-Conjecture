import Standard.LocalTrivial
import Mathlib.LinearAlgebra.TensorProduct.Pi
noncomputable section
namespace Standard.Coeff
open Based Filtration
open scoped TensorProduct
variable {B : TopCat.{0}} (b : B) (M : Type) [AddCommGroup M] [Module ℚ M]
variable [Module.Finite ℚ M]
abbrev Idx (M : Type) [AddCommGroup M] [Module ℚ M] := Fin (Module.finrank ℚ M)
def coords : M ≃ₗ[ℚ] (Idx M → ℚ) := (Module.finBasis ℚ M).equivFun
variable (i : ℕ)
def component (a : Cube B i → M) (k : Idx M) : Raw B i :=
  fun u => coords M (a u) k
def differential (a : Cube B i → M) (u : Cube B (i+1)) :=
  ∑ j : Fin (i+1), (-1:ℚ)^j.val • (a (u.comp (face j 1)) - a (u.comp (face j 0)))
theorem coordinateD (a : Cube B i → M) (k : Idx M) :
    component M (i+1) (differential M i a) k = delta B i (component M i a k) := by
  funext u
  simp only [component,differential,map_sum,map_smul,map_sub,Finset.sum_apply,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,delta,LinearMap.coe_mk,AddHom.coe_mk]

def cycles : Submodule ℚ (Cube B i → M) where
  carrier := {a | ∀ k, component M i a k ∈ ZV b i}
  zero_mem' k := by
    change component M i (0 : Cube B i → M) k ∈ ZV b i
    rw [show component M i (0 : Cube B i → M) k = 0 from funext fun u => by simp [component]]
    exact (ZV b i).zero_mem
  add_mem' := by
    intro a d ha hd k
    change component M i (a+d) k ∈ ZV b i
    rw [show component M i (a+d) k = component M i a k + component M i d k by funext u;simp [component]]
    exact (ZV b i).add_mem (ha k) (hd k)
  smul_mem' := by
    intro r a ha k
    change component M i (r • a) k ∈ ZV b i
    rw [show component M i (r • a) k = r • component M i a k by funext u;simp [component]]
    exact (ZV b i).smul_mem r (ha k)

theorem cyclesIff (a : Cube B i → M) :
    a ∈ cycles b M i ↔ (∀ u, degenerate u → a u = 0) ∧
      ∀ u, based b u → differential M i a u = 0 := by
  constructor
  · intro h
    constructor
    · intro u hu
      apply (coords M).injective
      rw [map_zero]
      exact funext fun k => (h k).1 u hu
    · intro u hu
      apply (coords M).injective
      rw [map_zero]
      funext k
      change component M (i+1) (differential M i a) k u = 0
      rw [coordinateD]
      exact (h k).2 u hu
  · rintro ⟨h,d⟩ k
    refine ⟨fun u hu => ?_,fun u hu => ?_⟩
    · simp [component,h u hu]
    · rw [← coordinateD]
      simp [component,d u hu]

def part (k : Idx M) : cycles b M i →ₗ[ℚ] ZV b i where
  toFun a := ⟨component M i a.val k,a.property k⟩
  map_add' a d := Subtype.ext (by funext u;simp [component])
  map_smul' r a := Subtype.ext (by funext u;simp [component])
def classes : cycles b M i →ₗ[ℚ] (Idx M → HV b i) :=
  LinearMap.pi fun k => (RV b i).mkQ.comp (part b M i k)
def combine (v : Idx M → Raw B i) (u : Cube B i) := (coords M).symm fun k => v k u
theorem extract (v : Idx M → Raw B i) (k : Idx M) :
    component M i (combine M i v) k = v k := by
  funext u
  simp [component,combine]
theorem onto : Function.Surjective (classes b M i) := by
  intro y
  choose v hv using fun k => (RV b i).mkQ_surjective (y k)
  let a := combine M i (fun k => (v k).val)
  have h : a ∈ cycles b M i := by
    intro k
    rw [show component M i a k = (v k).val from extract M i (fun k => (v k).val) k]
    exact (v k).property
  refine ⟨⟨a,h⟩,funext fun k => ?_⟩
  change (RV b i).mkQ (part b M i k ⟨a,h⟩) = y k
  rw [show part b M i k ⟨a,h⟩ = v k from Subtype.ext (extract M i (fun j => (v j).val) k),hv]

abbrev H := cycles b M i ⧸ LinearMap.ker (classes b M i)
def split : H b M i ≃ₗ[ℚ] (Idx M → HV b i) :=
  (classes b M i).quotKerEquivOfSurjective (onto b M i)
def tensor : HV b i ⊗[ℚ] M ≃ₗ[ℚ] H b M i :=
  ((TensorProduct.congr (LinearEquiv.refl ℚ (HV b i)) (coords M)).trans
    (TensorProduct.piScalarRight ℚ ℚ (HV b i) (Idx M))).trans (split b M i).symm
def pureCycle (a : ZV b i) (v : M) : cycles b M i := by
  refine ⟨fun u => a.val u • v, fun k => ?_⟩
  have e : component M i (fun u => a.val u • v) k = coords M v k • a.val := by
    funext u
    simp [component,mul_comm]
  rw [e]
  exact (ZV b i).smul_mem _ a.property
def pureClass (a : ZV b i) (v : M) : H b M i :=
  (LinearMap.ker (classes b M i)).mkQ (pureCycle b M i a v)
theorem pureTensor (a : ZV b i) (v : M) :
    tensor b M i ((RV b i).mkQ a ⊗ₜ[ℚ] v) = pureClass b M i a v := by
  apply (split b M i).injective
  simp only [tensor,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
    LinearEquiv.refl_apply,LinearEquiv.apply_symm_apply,TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  funext k
  change coords M v k • (RV b i).mkQ a = (RV b i).mkQ (part b M i k (pureCycle b M i a v))
  rw [← map_smul]
  apply congrArg
  apply Subtype.ext
  funext u
  simp [part,pureCycle,component,mul_comm]
end Standard.Coeff
