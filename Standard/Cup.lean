import Standard.TestPoint
import Mathlib.RingTheory.Finiteness.Basic
namespace Standard
noncomputable section
open scoped BigOperators
variable {X Y : TopCat.{0}} {n m : ℕ}

/-- Keep the listed coordinates in order, setting the others to e. -/
def side (s : Finset (Fin n)) (h : s.card = m) (e : unitInterval) : C(Box m,Box n) where
  toFun t i := if a : i ∈ s then t ((s.orderIsoOfFin h).symm ⟨i,a⟩) else e
  continuous_toFun := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [dif_pos hi]
      exact continuous_apply _
    · simp only [dif_neg hi]
      exact continuous_const

def crossings (s : Finset (Fin n)) : ℕ :=
  ∑ i ∈ s, (sᶜ.filter (fun j => j < i)).card

/-- Cubical Serre diagonal. The left face fixes complementary coordinates
at zero and the right face fixes the coordinates in s at one. -/
def cup (a : Raw X m) (b : Raw X n) : Raw X (m+n) := fun u =>
  ∑ s : Finset (Fin (m+n)), if hs : s.card = m then
    if ht : (sᶜ : Finset (Fin (m+n))).card = n then
      (-1 : ℚ)^crossings s * a (u.comp (side s hs 0)) * b (u.comp (side sᶜ ht 1))
    else 0 else 0

theorem pullCup (f : C(X,Y)) (a : Raw Y m) (b : Raw Y n) :
    pull f (cup a b) = cup (pull f a) (pull f b) := rfl

/-- A coordinatization of the direct sum with the specified cup product. -/
structure Total (X : TopCat.{0}) where
  A : Type
  [ring : Ring A]
  [alg : Algebra ℚ A]
  inc : ∀ n, H X n →ₗ[ℚ] A
  pr : ∀ n, A →ₗ[ℚ] H X n
  left : ∀ n x, pr n (inc n x) = x
  off : ∀ n m, n ≠ m → ∀ x, pr n (inc m x) = 0
  expansion : ∀ x, ∃ N : ℕ, (∑ i ∈ Finset.range N, inc i (pr i x)) = x
  unit : inc 0 (cls (constant X 1)) = 1
  product : ∀ m n (a : cycles X m) (b : cycles X n),
    ∃ z : cycles X (m+n), z.val = cup a.val b.val ∧
      inc (m+n) (cls z) = inc m (cls a) * inc n (cls b)

attribute [instance] Total.ring Total.alg
namespace Total
variable (R : Total X)
def G (i : ℤ) : Submodule ℚ R.A := if i < 0 then ⊥ else LinearMap.range (R.inc i.toNat)
theorem natG (n : ℕ) : R.G n = LinearMap.range (R.inc n) := by simp [G]
theorem inj (n : ℕ) : Function.Injective (R.inc n) :=
  Function.LeftInverse.injective (g := R.pr n) (R.left n)
theorem separate (x : R.A) (h : ∀ n, R.pr n x = 0) : x = 0 := by
  obtain ⟨N,e⟩ := R.expansion x
  simpa [h] using e.symm

theorem finite (h : finiteFamily (H X)) : Module.Finite ℚ R.A := by
  obtain ⟨hf,N,hN⟩ := h
  letI : ∀ i : Fin N, Module.Finite ℚ (H X i.val) := fun i => hf _
  let L : R.A →ₗ[ℚ] ((i : Fin N) → H X i.val) := LinearMap.pi (fun i => R.pr i.val)
  apply Module.Finite.of_injective L
  rw [injective_iff_map_eq_zero]
  intro x eq
  apply R.separate
  intro n
  by_cases hn : n < N
  · exact congrFun eq ⟨n,hn⟩
  · letI := hN n (le_of_not_gt hn)
    exact Subsingleton.elim _ _

theorem unit_nonzero (x : X) : (1 : R.A) ≠ 0 := by
  rw [← R.unit,← map_zero (R.inc 0)]
  exact fun e => constant_nonzero X x (R.inj _ e)

theorem preserves (S : Total Y) (f : C(X,Y)) (e : S.A ≃ₐ[ℚ] R.A)
    (he : ∀ n (z : cycles Y n), e (S.inc n (cls z)) =
      R.inc n (cls (restrictCycle f z))) (n : ℕ) (z : H Y n) :
    e (S.inc n z) ∈ R.G n := by
  obtain ⟨a,rfl⟩ := (rel Y n).mkQ_surjective z
  rw [natG]
  exact ⟨_,(he n a).symm⟩
end Total
end
end Standard
