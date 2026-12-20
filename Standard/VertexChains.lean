import Standard.CupFilter
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace Standard
namespace Based
open Filtration

/-- Factor a functional through a linear map, extending off its image. -/
theorem factor {U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (f : U →ₗ[ℚ] V) (l : U →ₗ[ℚ] ℚ) (h : ∀ u, f u = 0 → l u = 0) :
    ∃ g : V →ₗ[ℚ] ℚ, ∀ u, g (f u) = l u := by
  let j := (LinearMap.ker f).liftQ l (fun u hu => h u hu)
  obtain ⟨g,hg⟩ := (j.comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨g,fun u => ?_⟩
  have e := DFunLike.congr_fun hg (f.quotKerEquivRange (Submodule.Quotient.mk u))
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.quotKerEquivRange_apply_mk,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at e
  exact e

variable {X : TopCat.{0}} {n : ℕ}
abbrev Ambient (X : TopCat.{0}) (n : ℕ) := (normalized X n) →ₗ[ℚ] ℚ
def ev (u : Cube X n) : Ambient X n where
  toFun a := a.val u
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def test (a : normalized X n) : Ambient X n →ₗ[ℚ] ℚ where
  toFun c := c a
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Only finite sums of evaluations are chains. Degenerate evaluations are zero. -/
def chains (P : Cube X n → Prop) := Submodule.span ℚ (ev '' {u | P u})
theorem generator {P : Cube X n → Prop} {u : Cube X n} (hu : P u) : ev u ∈ chains P :=
  Submodule.subset_span ⟨u,hu,rfl⟩

def D (X : TopCat.{0}) (n : ℕ) : normalized X n →ₗ[ℚ] normalized X (n+1) :=
  ((delta X n).comp (normalized X n).subtype).codRestrict _ fun a => deltaNormalized a.property

def bd (X : TopCat.{0}) (n : ℕ) : Ambient X (n+1) →ₗ[ℚ] Ambient X n where
  toFun c := c.comp (D X n)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def readback (L : Ambient X n →ₗ[ℚ] ℚ) : normalized X n := by
  refine ⟨fun u => L (ev u),?_⟩
  intro u hu
  have e : ev u = 0 := LinearMap.ext fun a => a.property u hu
  change L (ev u) = 0
  rw [e,map_zero]

theorem evaluate {P : Cube X n → Prop} (L : Ambient X n →ₗ[ℚ] ℚ)
    {c : Ambient X n} (hc : c ∈ chains P) : c (readback L) = L c := by
  apply Submodule.span_induction (p := fun c _ => c (readback L) = L c) _ _ _ _ hc
  · rintro _ ⟨u,_,rfl⟩; rfl
  · simp
  · intro a b _ _ ha hb; simp [ha,hb]
  · intro r a _ ha; simp [ha]

theorem faces {P : Cube X n → Prop} (u : Cube X (n+1))
    (h : ∀ i a, a = 0 ∨ a = 1 → P (u.comp (face i a))) :
    bd X n (ev u) ∈ chains P := by
  have e : bd X n (ev u) = ∑ i : Fin (n+1), (-1 : ℚ)^i.val •
      (ev (u.comp (face i 1)) - ev (u.comp (face i 0))) := by
    apply LinearMap.ext
    intro z
    change delta X n z.val u = _
    simp only [delta,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,ev]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sub_mem _
    (generator (h i 1 (.inr rfl))) (generator (h i 0 (.inl rfl))))

abbrev allC (X : TopCat.{0}) (n : ℕ) := chains (X:=X) (n:=n) (fun _ => True)
abbrev atC (x : X) (n : ℕ) := chains (n:=n) (based x)

def closedChain (X : TopCat.{0}) : (n : ℕ) → Submodule ℚ (Ambient X n)
  | 0 => ⊤
  | k+1 => LinearMap.ker (bd X k)

/-- Serre II §3 p.444, expanded as surjectivity and injectivity on
homology of the inclusion. All four spaces consist of finite chains. -/
def Homology : Prop :=
  ∀ (X : TopCat.{0}) (x : X), PathConnectedSpace X → ∀ n,
  (∀ c ∈ allC X n, c ∈ closedChain X n →
    ∃ b ∈ atC x n, b ∈ closedChain X n ∧ c-b ∈ (allC X (n+1)).map (bd X n)) ∧
  (∀ b ∈ atC x n, b ∈ (allC X (n+1)).map (bd X n) →
    b ∈ (atC x (n+1)).map (bd X n))


theorem vanishes {P : Cube X n → Prop} {z : normalized X n}
    (h : ∀ u, P u → z.val u = 0) {c : Ambient X n} (hc : c ∈ chains P) : c z = 0 := by
  have hk : chains P ≤ LinearMap.ker (test z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact h u hu
  exact hk hc

theorem exact_on_all (z : normalized X n)
    (hz : ∀ c ∈ allC X n, c ∈ closedChain X n → c z = 0) : z.val ∈ boundaries X n := by
  cases n with
  | zero =>
    exact (show z.val = 0 from funext fun u => hz (ev u) (generator trivial) (Submodule.mem_top))
  | succ k =>
    let S := allC X (k+1)
    obtain ⟨L,hL⟩ := factor ((bd X k).comp S.subtype) ((test z).comp S.subtype)
      (fun u e => hz u.val u.property e)
    refine ⟨_,(readback L).property,?_⟩
    funext u
    have e : bd X k (ev u) ∈ allC X k := faces u (fun _ _ _ => trivial)
    exact (evaluate L e).trans (hL ⟨ev u,generator trivial⟩)

def ZV (x : X) (n : ℕ) : Submodule ℚ (Raw X n) where
  carrier := {z | z ∈ normalized X n ∧ ∀ u, based x u → delta X n z u = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun u _ => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1,fun u hu => by
    simp [ha.2 u hu,hb.2 u hu]⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem _ _ ha.1,fun u hu => by simp [ha.2 u hu]⟩

def vanishAt (x : X) (n : ℕ) : Submodule ℚ (Raw X n) where
  carrier := {z | ∀ u, based x u → z u = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb u hu => by simp [ha u hu,hb u hu]
  smul_mem' := fun r a ha u hu => by simp [ha u hu]

def RV (x : X) (n : ℕ) := (boundaries X n ⊔ vanishAt x n).comap (ZV x n).subtype
abbrev HV (x : X) (n : ℕ) := ZV x n ⧸ RV x n
variable (x : X)
def incl (n : ℕ) : cycles X n →ₗ[ℚ] ZV x n :=
  (cycles X n).subtype.codRestrict _ fun a =>
    ⟨a.property.1, fun u _ => congrFun (LinearMap.mem_ker.mp a.property.2) u⟩
def restrict (n : ℕ) : H X n →ₗ[ℚ] HV x n :=
  (rel X n).mapQ _ (incl x n) fun _ ha => (le_sup_left : boundaries X n ≤
    boundaries X n ⊔ vanishAt x n) ha

theorem liftCycle (hom : Homology) (hx : PathConnectedSpace X) (z : ZV x n) :
    ∃ a : cycles X n, ∀ u, based x u → a.val u = z.val u := by
  let W := (allC X (n+1)).map (bd X n)
  let S := atC x n
  let v : normalized X n := ⟨z.val,z.property.1⟩
  let f := S.subtype.coprod W.subtype
  let l := ((test v).comp S.subtype).coprod (0 : W →ₗ[ℚ] ℚ)
  have hk : ∀ u, f u = 0 → l u = 0 := by
    rintro ⟨b,w⟩ h
    change b.val + w.val = 0 at h
    have bw : b.val ∈ W := (eq_neg_of_add_eq_zero_left h).symm ▸ W.neg_mem w.property
    obtain ⟨d,hd,he⟩ := (hom X x hx n).2 b.val b.property bw
    change b.val v + 0 = 0
    rw [add_zero,← he]
    exact vanishes (z:=D X n v) z.property.2 hd
  obtain ⟨L,hL⟩ := factor f l hk
  have hs (b : S) : L b.val = b.val v := by
    have e := hL (b,0)
    change L (b.val + 0) = b.val v + 0 at e
    simpa using e
  have hw (w : W) : L w.val = 0 := by
    have e := hL (0,w)
    change L (0 + w.val) = (0 : Ambient X n) v + 0 at e
    simpa using e
  refine ⟨⟨_,(readback L).property,LinearMap.mem_ker.mpr ?_⟩,fun u hu => hs ⟨ev u,generator hu⟩⟩
  funext u
  have e : bd X n (ev u) ∈ allC X n := faces u (fun _ _ _ => trivial)
  exact (evaluate L e).trans (hw ⟨_,ev u,generator trivial,rfl⟩)

theorem bijective (hom : Homology) (hx : PathConnectedSpace X) (n : ℕ) :
    Function.Bijective (restrict x n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u
    obtain ⟨a,rfl⟩ := (rel X n).mkQ_surjective u
    intro h
    have hm : a.val ∈ boundaries X n ⊔ vanishAt x n :=
      (Submodule.Quotient.mk_eq_zero (RV x n)).mp (show (RV x n).mkQ (incl x n a) = 0 from h)
    obtain ⟨b,hb,c,hc,e⟩ := Submodule.mem_sup.mp hm
    have hcy : c ∈ cycles X n := by
      rw [show c = a.val - b from by rw [← e,add_sub_cancel_left]]
      exact Submodule.sub_mem _ a.property (boundaryCycle hb)
    have cb : c ∈ boundaries X n := by
      apply exact_on_all (X:=X) (n:=n) ⟨c,hcy.1⟩
      intro d hd dz
      obtain ⟨s,hs,_,t,_,et⟩ := (hom X x hx n).1 d hd dz
      let v : normalized X n := ⟨c,hcy.1⟩
      have zero : D X n v = 0 := Subtype.ext (LinearMap.mem_ker.mp hcy.2)
      have eq := DFunLike.congr_fun et v
      change t (D X n v) = d v - s v at eq
      rw [zero,map_zero,vanishes (z:=v) hc hs,sub_zero] at eq
      exact eq.symm
    exact (cls_eq_zero a).mpr (e ▸ (boundaries X n).add_mem hb cb)
  · intro y
    obtain ⟨z,rfl⟩ := (RV x n).mkQ_surjective y
    obtain ⟨a,ha⟩ := liftCycle x hom hx z
    refine ⟨cls a,?_⟩
    change (RV x n).mkQ (incl x n a) = (RV x n).mkQ z
    rw [← sub_eq_zero,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact (le_sup_right : vanishAt x n ≤ boundaries X n ⊔ vanishAt x n)
      (show a.val - z.val ∈ vanishAt x n from fun u hu => sub_eq_zero.mpr (ha u hu))
end Based
end Standard
