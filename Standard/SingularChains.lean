import Standard.SimplexSquared
import Standard.VertexChains
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace Standard.Singular
open Module
variable {X : TopCat.{0}} {n : ℕ}

/-- Unnormalized rational chains on all continuous singular simplices. -/
abbrev Chains (X : TopCat.{0}) (n : ℕ) := C(simplex n,X) →₀ ℚ
def gen (u : C(simplex n,X)) : Chains X n := Finsupp.single u 1

def evaluate (a : Co X n) : Dual ℚ (Chains X n) := Finsupp.linearCombination ℚ a

theorem onGen (a : Co X n) (u : C(simplex n,X)) : evaluate a (gen u) = a u := by
  simp [gen,evaluate]

theorem genExt {V : Type} [AddCommGroup V] [Module ℚ V]
    {f g : Chains X n →ₗ[ℚ] V} (h : ∀ u, f (gen u) = g (gen u)) : f = g := by
  apply Finsupp.lhom_ext
  intro u b
  have e : Finsupp.single u b = b • gen u := by simp [gen,Finsupp.smul_single]
  rw [e,map_smul,map_smul,h]

def evaluation (X : TopCat.{0}) (n : ℕ) : Co X n ≃ₗ[ℚ] Dual ℚ (Chains X n) where
  toFun := evaluate
  invFun L u := L (gen u)
  left_inv a := funext (onGen a)
  right_inv L := genExt (fun u => onGen _ u)
  map_add' a b := genExt (fun u => by simp [onGen])
  map_smul' r a := genExt (fun u => by simp [onGen])

def boundary (X : TopCat.{0}) (n : ℕ) : Chains X (n+1) →ₗ[ℚ] Chains X n :=
  Finsupp.linearCombination ℚ (fun u => ∑ i : Fin (n+2), (-1:ℚ)^i.val • gen (u.comp (face i)))

theorem boundaryGen (u : C(simplex (n+1),X)) :
    boundary X n (gen u) = ∑ i : Fin (n+2), (-1:ℚ)^i.val • gen (u.comp (face i)) := by
  unfold boundary
  change Finsupp.linearCombination ℚ _ (Finsupp.single u 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem adjoint (a : Co X n) (c : Chains X (n+1)) :
    evaluate (d X n a) c = evaluate a (boundary X n c) := by
  have e : evaluate (d X n a) = (evaluate a).comp (boundary X n) := by
    apply genExt
    intro u
    rw [onGen,LinearMap.comp_apply,boundaryGen,map_sum]
    simp only [map_smul,onGen,smul_eq_mul]
    rfl
  exact DFunLike.congr_fun e c

theorem square (c : Chains X (n+2)) : boundary X n (boundary X (n+1) c) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro L
  obtain ⟨a,rfl⟩ := (evaluation X n).surjective L
  change evaluate a _ = _
  rw [← adjoint,← adjoint,dSquared]
  exact DFunLike.congr_fun (map_zero (evaluation X _)) c

def cyclesC (X : TopCat.{0}) : (n : ℕ) → Submodule ℚ (Chains X n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (boundary X n)

def intoCycles (X : TopCat.{0}) (n : ℕ) : Chains X (n+1) →ₗ[ℚ] cyclesC X n :=
  (boundary X n).codRestrict _ (fun c => by
    cases n with
    | zero => exact Submodule.mem_top
    | succ k => exact LinearMap.mem_ker.mpr (square c))

abbrev relationsC (X : TopCat.{0}) (n : ℕ) := LinearMap.range (intoCycles X n)
abbrev Homology (X : TopCat.{0}) (n : ℕ) := cyclesC X n ⧸ relationsC X n

theorem annihilator (a : Co X n) :
    (∀ c : cyclesC X n, evaluate a c.val = 0) ↔ a ∈ B X n := by
  cases n with
  | zero =>
    constructor
    · intro h
      exact (show a = 0 from funext fun u => (onGen a u).symm.trans (h ⟨gen u,Submodule.mem_top⟩))
    · intro h c
      rw [show a = 0 from h]
      exact DFunLike.congr_fun (map_zero (evaluation X _)) c.val
  | succ k =>
    constructor
    · intro h
      obtain ⟨L,hL⟩ := Based.factor (boundary X k) (evaluate a) (fun u e => h ⟨u,e⟩)
      obtain ⟨b,rfl⟩ := (evaluation X k).surjective L
      refine ⟨b,?_⟩
      apply (evaluation X (k+1)).injective
      exact LinearMap.ext fun c => (adjoint b c).trans (hL c)
    · rintro ⟨b,rfl⟩ c
      rw [adjoint,show boundary X k c.val = 0 from c.property,map_zero]
end Standard.Singular
