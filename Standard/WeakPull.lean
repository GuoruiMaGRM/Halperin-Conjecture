import Standard.EdgeSecond
noncomputable section
namespace Standard
variable {X Y : TopCat.{0}}

namespace Total
variable (A : Total X) (B : Total Y) (f : C(Y,X))
theorem elements (P : A.A → Prop) (hz : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (hi : ∀ n z, P (A.inc n z)) (u : A.A) : P u := by
  obtain ⟨N,h⟩ := A.expansion u
  rw [← h]
  exact Finset.sum_induction _ P ha hz (fun i _ => hi i _)

theorem extPr {u v : A.A} (h : ∀ i, A.pr i u = A.pr i v) : u = v := by
  apply sub_eq_zero.mp
  apply A.separate
  intro i
  rw [map_sub,h,sub_self]

theorem projInc (n : ℕ) (z : H X n) (i : ℕ) :
    B.pr i (B.inc n (induced f n z)) = induced f i (A.pr i (A.inc n z)) := by
  by_cases h : i = n
  · subst i
    rw [A.left,B.left]
  · rw [A.off i n h,B.off i n h,map_zero]

theorem make (u : A.A) : ∃ v : B.A, ∀ i, B.pr i v = induced f i (A.pr i u) := by
  revert u
  apply A.elements
  · exact ⟨0,by simp⟩
  · rintro u v ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by intro i; rw [map_add,ha,hb,map_add,map_add]⟩
  · intro n z
    exact ⟨_,A.projInc B f n z⟩

def pullLin : A.A →ₗ[ℚ] B.A where
  toFun u := (A.make B f u).choose
  map_add' := by
    intro u v
    apply B.extPr
    intro i
    rw [(A.make B f (u+v)).choose_spec,map_add,map_add,map_add,
      (A.make B f u).choose_spec,(A.make B f v).choose_spec]
  map_smul' := by
    intro c u
    apply B.extPr
    intro i
    rw [(A.make B f (c • u)).choose_spec,map_smul,map_smul,map_smul,
      (A.make B f u).choose_spec]
    rfl

theorem pullInc (n : ℕ) (z : H X n) :
    A.pullLin B f (A.inc n z) = B.inc n (induced f n z) :=
  B.extPr fun i => ((A.make B f (A.inc n z)).choose_spec i).trans (A.projInc B f n z i).symm

theorem pullProduct (m n : ℕ) (a : H X m) (b : H X n) :
    A.pullLin B f (A.inc m a * A.inc n b) =
      A.pullLin B f (A.inc m a) * A.pullLin B f (A.inc n b) := by
  obtain ⟨a,rfl⟩ := (rel X m).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (rel X n).mkQ_surjective b
  obtain ⟨z,hz,ez⟩ := A.product m n a b
  obtain ⟨w,hw,ew⟩ := B.product m n (restrictCycle f a) (restrictCycle f b)
  have e : restrictCycle f z = w := by
    apply Subtype.ext
    change pull f z.val = w.val
    rw [hz,pullCup,hw]
    rfl
  change A.pullLin B f (A.inc m (cls a) * A.inc n (cls b)) = _
  rw [← ez,pullInc,induced_cls,e,ew]
  rw [pullInc,pullInc]
  rfl

def pullAlg : A.A →ₐ[ℚ] B.A :=
  AlgHom.ofLinearMap (A.pullLin B f) (by rw [← A.unit,pullInc]; exact B.unit) (by
    apply A.elements
    · simp
    · intro u v hu hv w
      rw [add_mul,map_add,hu,hv,map_add,add_mul]
    · intro m a
      apply A.elements
      · simp
      · intro u v hu hv
        rw [mul_add,map_add,hu,hv,map_add,mul_add]
      · exact fun n b => A.pullProduct B f m n a b)

theorem bij (h : ∀ i, Function.Bijective (induced f i)) : Function.Bijective (A.pullAlg B f) := by
  constructor
  · intro u v e
    apply A.extPr
    intro i
    apply (h i).1
    rw [← (A.make B f u).choose_spec,← (A.make B f v).choose_spec]
    exact congrArg (B.pr i) e
  · apply B.elements
    · exact ⟨0,map_zero _⟩
    · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨u+v,map_add _ _ _⟩
    · intro n z
      obtain ⟨w,rfl⟩ := (h n).2 z
      exact ⟨_,A.pullInc B f n w⟩

theorem gradedPull (h : ∀ i, Function.Bijective (induced f i)) (i : ℤ) (u : A.A) :
    A.pullAlg B f u ∈ B.G i ↔ u ∈ A.G i := by
  by_cases hi : i < 0
  · simp only [G,if_pos hi,Submodule.mem_bot]
    rw [← map_zero (A.pullAlg B f),(A.bij B f h).1.eq_iff]
  simp only [G,if_neg hi]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,rfl⟩ := (h i.toNat).2 z
    exact ⟨a,(A.bij B f h).1 ((A.pullInc B f _ a).trans hz)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(A.pullInc B f _ z).symm⟩
end Total

def WeakPull : Prop :=
  ∀ (X Y : TopCat.{0}) (c : C(Y,X)), kSpace X → SimplyConnectedSpace X →
    cellular Y → weak c → SimplyConnectedSpace Y ∧ Nonempty (Total X) ∧ Nonempty (Total Y) ∧
      (∀ i, Function.Bijective (induced c i)) ∧
      ∀ y : Y, ∀ i, Nonempty (ratPi Y y i ≃ₗ[ℚ] ratPi X (c y) i)

theorem weakFromPull (h : WeakPull) : WeakInvariant := by
  intro X Y c k s cy w
  obtain ⟨sy,⟨A⟩,⟨B⟩,b,π⟩ := h X Y c k s cy w
  exact ⟨sy,A,B,AlgEquiv.ofBijective (A.pullAlg B c) (A.bij B c b),
    A.gradedPull B c b,fun n z => A.pullInc B c n (cls z),π⟩
end Standard
