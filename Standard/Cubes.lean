import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.Ring
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort

noncomputable section
namespace Standard
open scoped TensorProduct
abbrev Box (n : ℕ) := Fin n → unitInterval
abbrev Cube (X : TopCat.{0}) (n : ℕ) := C(Box n,X)
abbrev Raw (X : TopCat.{0}) (n : ℕ) := Cube X n → ℚ
variable {X Y : TopCat.{0}} {n : ℕ}

def face (i : Fin (n+1)) (e : unitInterval) : C(Box n,Box (n+1)) where
  toFun t := Fin.insertNth (α := fun _ => unitInterval) i e t
  continuous_toFun := by
    apply continuous_pi
    intro j
    cases j using Fin.succAboveCases i with
    | p j => simp only [Fin.insertNth_apply_succAbove]; exact (continuous_apply j : Continuous (fun x : Box n => x j))
    | x => simp only [Fin.insertNth_apply_same]; exact continuous_const

/-- Serre (1951), Ch. II, §1, p. 439. Only independence of the last
coordinate counts. The greatest-index witness excludes dimension zero. -/
def degenerate (u : Cube X n) : Prop :=
  ∃ i : Fin n, (∀ j, j ≤ i) ∧ ∀ t s : Box n, (∀ j, j ≠ i → t j = s j) → u t = u s

def normalized (X : TopCat.{0}) (n : ℕ) : Submodule ℚ (Raw X n) where
  carrier := {z | ∀ u, degenerate u → z u = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy u hu => by simp [hx u hu,hy u hu]
  smul_mem' := fun a x hx u hu => by simp [hx u hu]

def delta (X : TopCat.{0}) (n : ℕ) : Raw X n →ₗ[ℚ] Raw X (n+1) where
  toFun z u := ∑ i : Fin (n+1), (-1 : ℚ)^i.val *
    (z (u.comp (face i 1)) - z (u.comp (face i 0)))
  map_add' := by
    intro x y
    ext u
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' := by
    intro a z
    ext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def cycles (X : TopCat.{0}) (n : ℕ) :=
  normalized X n ⊓ LinearMap.ker (delta X n)
def boundaries (X : TopCat.{0}) : (n : ℕ) → Submodule ℚ (Raw X n)
  | 0 => ⊥
  | n+1 => (normalized X n).map (delta X n)
def rel (X : TopCat.{0}) (n : ℕ) := (boundaries X n).comap (cycles X n).subtype
abbrev H (X : TopCat.{0}) (n : ℕ) := (cycles X n) ⧸ rel X n
def cls (z : cycles X n) : H X n := (rel X n).mkQ z

theorem cls_eq_zero (z : cycles X n) : cls z = 0 ↔ z.val ∈ boundaries X n :=
  Submodule.Quotient.mk_eq_zero _

def pull (f : C(X,Y)) (z : Raw Y n) : Raw X n := fun u => z (f.comp u)
theorem delta_pull (f : C(X,Y)) (z : Raw Y n) :
    delta X n (pull f z) = pull f (delta Y n z) := rfl

def restrictCycle (f : C(X,Y)) (z : cycles Y n) : cycles X n := by
  refine ⟨pull f z.val,?_,?_⟩
  · intro u hu
    obtain ⟨i,top,h⟩ := hu
    exact z.property.1 _ ⟨i,top,fun t s eq => congrArg f (h t s eq)⟩
  · apply LinearMap.mem_ker.mpr
    rw [delta_pull,LinearMap.mem_ker.mp z.property.2]
    rfl

def Onto (f : C(X,Y)) : Prop :=
  ∀ n, ∀ z : cycles X n, ∃ w : cycles Y n, cls (restrictCycle f w) = cls z

def finiteFamily (A : ℕ → Type) [∀ n, AddCommGroup (A n)] [∀ n, Module ℚ (A n)] :=
  (∀ n, Module.Finite ℚ (A n)) ∧ ∃ N, ∀ n, N ≤ n → Subsingleton (A n)
def euler (X : TopCat.{0}) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ)^n * (Module.finrank ℚ (H X n) : ℤ)
abbrev ratPi (X : TopCat.{0}) (x : X) (i : ℕ) :=
  ℚ ⊗[ℤ] Additive (HomotopyGroup.Pi (i+2) X x)
def elliptic (X : TopCat.{0}) : Prop :=
  SimplyConnectedSpace X ∧ finiteFamily (H X) ∧
    ∀ x : X, finiteFamily (ratPi X x)
def cellular (X : TopCat.{0}) := T2Space X ∧ Nonempty (Topology.CWComplex (Set.univ : Set X))

def post (f : C(X,Y)) {x : X} (a : GenLoop (Fin n) X x) : GenLoop (Fin n) Y (f x) :=
  ⟨f.comp a.val, fun y h => congrArg f (a.property y h)⟩

/-- For path-connected spaces, bijection on relative cube classes at each basepoint. -/
def weak (f : C(X,Y)) : Prop :=
  PathConnectedSpace X ∧ PathConnectedSpace Y ∧
  ∀ (x : X) (n : ℕ),
    (∀ a b : GenLoop (Fin (n+1)) X x,
      GenLoop.Homotopic (post f a) (post f b) ↔ GenLoop.Homotopic a b) ∧
    (∀ b : GenLoop (Fin (n+1)) Y (f x),
      ∃ a : GenLoop (Fin (n+1)) X x, GenLoop.Homotopic (post f a) b)
end Standard
