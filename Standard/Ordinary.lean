import Standard.Final
noncomputable section
namespace Standard
namespace Ordinary
open Filtration
variable {X : TopCat.{0}} {m n k : ℕ}

theorem zeroL (b : Raw X n) (k : ℕ) : prodAt (0 : Raw X m) b k = 0 := by
  simpa using smulL (0:ℚ) (0 : Raw X m) b k
theorem zeroR (a : Raw X m) (k : ℕ) : prodAt a (0 : Raw X n) k = 0 := by
  simpa using smulR (0:ℚ) a (0 : Raw X n) k

def pair (a : cycles X m) (b : cycles X n) : cycles X (m+n) := by
  refine ⟨cup a.val b.val,cupNormalized a.property.1 b.property.1,LinearMap.mem_ker.mpr ?_⟩
  rw [leibniz,LinearMap.mem_ker.mp a.property.2,LinearMap.mem_ker.mp b.property.2,
    zeroL,zeroR,smul_zero,zero_add]

theorem exactProd {a : Raw X m} {b : Raw X n} (ha : a ∈ normalized X m)
    (hb : b ∈ normalized X n) (e : k = m+n) :
    delta X k (prodAt a b k) ∈ boundaries X (k+1) := by
  subst k
  exact ⟨_,by rw [prodCup]; exact cupNormalized ha hb,rfl⟩

theorem killL (a : cycles X m) (b : cycles X n) (ha : a.val ∈ boundaries X m) :
    cls (pair a b) = 0 := by
  apply (cls_eq_zero _).mpr
  change cup a.val b.val ∈ _
  rw [← prodCup]
  cases m with
  | zero => rw [show a.val = 0 from ha,zeroL]; exact Submodule.zero_mem _
  | succ m =>
    obtain ⟨u,hu,e⟩ := ha
    have h := exactProd hu b.property.1 rfl
    rw [ruleAt,LinearMap.mem_ker.mp b.property.2,zeroR,smul_zero,add_zero,e] at h
    rw [Nat.succ_add]
    exact h

theorem killR (a : cycles X m) (b : cycles X n) (hb : b.val ∈ boundaries X n) :
    cls (pair a b) = 0 := by
  apply (cls_eq_zero _).mpr
  change cup a.val b.val ∈ _
  rw [← prodCup]
  cases n with
  | zero => rw [show b.val = 0 from hb,zeroR]; exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨v,hv,e⟩ := hb
    have h := exactProd a.property.1 hv rfl
    rw [ruleAt,LinearMap.mem_ker.mp a.property.2,zeroL,zero_add,e] at h
    exact (Submodule.smul_mem_iff _ (show (-1:ℚ)^m ≠ 0 by simp)).mp h

def raw (X : TopCat.{0}) (m n : ℕ) :
    cycles X m →ₗ[ℚ] cycles X n →ₗ[ℚ] H X (m+n) :=
  LinearMap.mk₂ ℚ (fun a b => (rel X _).mkQ (pair a b))
    (fun a c b => by
      rw [← map_add]; apply congrArg _; apply Subtype.ext
      simpa only [prodCup] using addL a.val c.val b.val (m+n))
    (fun u a b => by
      rw [← map_smul]; apply congrArg _; apply Subtype.ext
      simpa only [prodCup] using smulL u a.val b.val (m+n))
    (fun a b c => by
      rw [← map_add]; apply congrArg _; apply Subtype.ext
      simpa only [prodCup] using addR a.val b.val c.val (m+n))
    (fun u a b => by
      rw [← map_smul]; apply congrArg _; apply Subtype.ext
      simpa only [prodCup] using smulR u a.val b.val (m+n))

def half (X : TopCat.{0}) (m n : ℕ) :=
  (rel X m).liftQ (raw X m n) (by
    intro a ha
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun b => killL a b ha))

def product (X : TopCat.{0}) (m n : ℕ) : H X m →ₗ[ℚ] H X n →ₗ[ℚ] H X (m+n) :=
  ((rel X n).liftQ (half X m n).flip (by
    intro b hb
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    obtain ⟨a,rfl⟩ := (rel X m).mkQ_surjective u
    exact killR a b hb)).flip

abbrev SumH (X : TopCat.{0}) := DirectSum ℕ (H X)
abbrev put (X : TopCat.{0}) := DirectSum.lof ℚ ℕ (H X)
abbrev pr (X : TopCat.{0}) := DirectSum.component ℚ ℕ (H X)
def atom (a : cycles X n) := put X n (cls a)

def entry (X : TopCat.{0}) (m n : ℕ) :
    H X m →ₗ[ℚ] H X n →ₗ[ℚ] SumH X :=
  LinearMap.mk₂ ℚ (fun a b => put X _ (product X m n a b))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def timesH (X : TopCat.{0}) : SumH X →ₗ[ℚ] SumH X →ₗ[ℚ] SumH X :=
  DirectSum.toModule ℚ ℕ _ fun i =>
    (DirectSum.toModule ℚ ℕ _ fun j => (entry X i j).flip).flip

theorem compute (a : cycles X m) (b : cycles X n) :
    timesH X (atom a) (atom b) = atom (pair a b) := by
  unfold atom timesH put
  rw [DirectSum.toModule_lof,LinearMap.flip_apply,DirectSum.toModule_lof]
  rfl

theorem atoms {P : SumH X → Prop} (z : SumH X) (zero : P 0)
    (pure : ∀ m (a : cycles X m), P (atom a))
    (add : ∀ a b, P a → P b → P (a+b)) : P z := by
  refine DirectSum.induction_on z zero ?_ add
  intro m u
  obtain ⟨a,rfl⟩ := (rel X m).mkQ_surjective u
  exact pure m a

theorem expansion (z : SumH X) :
    ∃ N : ℕ, (∑ i ∈ Finset.range N, put X i (pr X i z)) = z := by
  suffices ∃ N : ℕ, ∀ M ≥ N, (∑ i ∈ Finset.range M, put X i (pr X i z)) = z by
    obtain ⟨N,h⟩ := this
    exact ⟨N,h N le_rfl⟩
  induction z using atoms with
  | zero => exact ⟨0,by simp⟩
  | pure m a =>
    refine ⟨m+1,?_⟩
    intro M h
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr h)]
    · simp [atom,put,pr]
    · intro i _ hi
      simp [atom,pr,put,DirectSum.component.of,hi.symm]
  | add a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    refine ⟨max i j,fun M h => ?_⟩
    simp only [map_add,Finset.sum_add_distrib,hi M (by omega),hj M (by omega)]
end Ordinary
end Standard
