import Standard.SingularRing
noncomputable section
namespace Standard
namespace Singular
namespace Theta
variable {X Y : TopCat.{0}} {m n : ℕ}

def cone (r : unitInterval) (v : simplex n) : simplex (n+1) :=
  ⟨Fin.cons (α:=fun _ => ℝ) (1-(r:ℝ)) (fun i => (r:ℝ)*v.val i),by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact sub_nonneg.mpr r.2.2
      | succ i => rw [Fin.cons_succ]; exact mul_nonneg r.2.1 (v.property.1 i)
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,← Finset.mul_sum,v.property.2,mul_one,sub_add_cancel]⟩

theorem coneContinuous {A : Type} [TopologicalSpace A] {r : A → unitInterval} {v : A → simplex n}
    (h : Continuous r) (k : Continuous v) : Continuous (fun a => cone (r a) (v a)) := by
  have cr := continuous_subtype_val.comp h
  have cv : Continuous (fun a => (v a).val) := continuous_subtype_val.comp k
  apply Continuous.subtype_mk
  apply Continuous.finCons (π:=fun _ => ℝ) (continuous_const.sub cr)
  exact continuous_pi fun i => cr.mul ((continuous_apply i).comp cv)

def tail (t : Box (n+1)) : Box n := fun i => t i.succ
def theta : (n : ℕ) → C(Box n,simplex n)
  | 0 => ContinuousMap.const _ ⟨fun _ => 1,fun _ => zero_le_one, by simp⟩
  | n+1 => ⟨fun t => cone (t 0) (theta n (tail t)),
      coneContinuous (continuous_apply 0) ((theta n).continuous.comp
        (show Continuous (tail (n:=n)) from continuous_pi fun i => continuous_apply i.succ))⟩

def pull (X : TopCat.{0}) (n : ℕ) : Raw X n →ₗ[ℚ] Co X n where
  toFun a u := a (u.comp (theta n))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem natural (f : C(X,Y)) (a : Raw Y n) (u : C(simplex n,X)) :
    pull X n (Standard.pull f a) u = pull Y n a (f.comp u) := rfl

/-- The two chain statements of Serre II §1 p.442, on the explicit map. -/
def Chain : Prop := ∀ (X : TopCat.{0}) (n) (a : normalized X n),
  d X n (pull X n a.val) = pull X (n+1) (delta X n a.val)
def Multiplicative : Prop := ∀ (X : TopCat.{0}) (m n)
  (a : normalized X m) (b : normalized X n),
  pull X (m+n) (cup a.val b.val) = aw (pull X m a.val) (pull X n b.val)

def cyclesMap (c : Chain) (X : TopCat.{0}) (n : ℕ) : cycles X n →ₗ[ℚ] Z X n := by
  refine ((pull X n).comp (cycles X n).subtype).codRestrict _ ?_
  intro a
  apply LinearMap.mem_ker.mpr
  change d X n (pull X n a.val) = 0
  exact (c X n ⟨a.val,a.property.1⟩).trans
    (by change pull X (n+1) (delta X n a.val) = 0; rw [LinearMap.mem_ker.mp a.property.2,map_zero])

def inducedMap (c : Chain) (X : TopCat.{0}) (n : ℕ) : H X n →ₗ[ℚ] S X n := by
  refine (rel X n).mapQ _ (cyclesMap c X n) ?_
  intro a ha
  change a.val ∈ boundaries X n at ha
  change pull X n a.val ∈ B X n
  cases n with
  | zero =>
    rw [show a.val = 0 from ha,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨u,hu,e⟩ := ha
    rw [← e]
    exact ⟨pull X n u,c X n ⟨u,hu⟩⟩

def Isomorphism (c : Chain) : Prop :=
  ∀ (X : TopCat.{0}) n, Function.Bijective (inducedMap c X n)

def comparison (c : Chain) (iso : Isomorphism c) : Comparison where
  e X n := LinearEquiv.ofBijective _ (iso X n)
  naturality := by
    intro A B f k z
    obtain ⟨a,rfl⟩ := (rel A k).mkQ_surjective z
    rfl

def cartan (c : Chain) (mul : Multiplicative) (iso : Isomorphism c) : CartanSerre where
  toComparison := comparison c iso
  cup_map := by
    intro A i j a b
    refine ⟨cyclesMap c A i a,cyclesMap c A j b,cyclesMap c A _ (Ordinary.pair a b),
      ?_,?_,mul A i j ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩,?_⟩
    all_goals unfold Ordinary.atom; rw [wholePut]; rfl

end Theta
end Singular
end Standard
