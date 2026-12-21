import Standard.LocalTrivial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace Standard.FreeCubes
open Based Filtration
variable {X B : TopCat.{0}} {n : ℕ}
abbrev Free (X : TopCat.{0}) (n : ℕ) := Cube X n →₀ ℚ
def gen (u : Cube X n) : Free X n := Finsupp.single u 1
def deg (X : TopCat.{0}) (n : ℕ) : Submodule ℚ (Free X n) :=
  Submodule.span ℚ (gen '' {u | degenerate u})
abbrev Cb (X : TopCat.{0}) (n : ℕ) := Free X n ⧸ deg X n
def cube (u : Cube X n) := (deg X n).mkQ (gen u)
theorem kill (u : Cube X n) (h : degenerate u) : cube u = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨u,h,rfl⟩)
def linear (f : Cube X n → Ambient X n) : Free X n →ₗ[ℚ] Ambient X n :=
  Finsupp.linearCombination ℚ f
theorem onGen {M : Type} [AddCommGroup M] [Module ℚ M] (f : Cube X n → M) (u : Cube X n) :
    Finsupp.linearCombination ℚ f (gen u) = f u := by
  simp [gen]

theorem freeExt {M : Type} [AddCommGroup M] [Module ℚ M]
    {f g : Free X n →ₗ[ℚ] M} (h : ∀ u, f (gen u) = g (gen u)) : f = g := by
  apply Finsupp.lhom_ext
  intro u b
  have e : Finsupp.single u b = b • gen u := by simp [gen,Finsupp.smul_single]
  rw [e,map_smul,map_smul,h]

def realize (X : TopCat.{0}) (n : ℕ) : Cb X n →ₗ[ℚ] Ambient X n := by
  refine (deg X n).liftQ (linear ev) (Submodule.span_le.mpr ?_)
  rintro _ ⟨u,hu,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,linear,onGen]
  exact LinearMap.ext fun a => a.property u hu

theorem realizeCube (u : Cube X n) : realize X n (cube u) = ev u := onGen _ _
theorem inject (X : TopCat.{0}) (n : ℕ) : Function.Injective (realize X n) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro L
  let a : normalized X n := ⟨fun u => L (cube u),fun u hu => by simp only [kill u hu,map_zero]⟩
  have eq : L.comp (deg X n).mkQ = ((test a).comp (realize X n)).comp (deg X n).mkQ := by
    apply freeExt
    intro u
    change L (cube u) = test a (realize X n (cube u))
    rw [realizeCube]
    rfl
  obtain ⟨v,rfl⟩ := (deg X n).mkQ_surjective c
  change L.comp (deg X n).mkQ v = _
  rw [eq,LinearMap.comp_apply,LinearMap.comp_apply,hc,map_zero]

def sub (P : Cube X n → Prop) := Submodule.span ℚ (cube '' {u | P u})
theorem image (P : Cube X n → Prop) :
    (sub P).map (realize X n) = chains P := by
  rw [sub,Submodule.map_span,Set.image_image]
  simp only [realizeCube,chains]
theorem full (X : TopCat.{0}) (n : ℕ) :
    sub (fun _ : Cube X n => True) = ⊤ := by
  apply top_unique
  intro c _
  obtain ⟨v,rfl⟩ := (deg X n).mkQ_surjective c
  let D := sub (fun _ : Cube X n => True)
  have eq : D.mkQ.comp (deg X n).mkQ = 0 := by
    apply freeExt
    intro u
    exact (Submodule.Quotient.mk_eq_zero D).mpr
      (show cube u ∈ D from Submodule.subset_span ⟨u,trivial,rfl⟩)
  exact (Submodule.Quotient.mk_eq_zero D).mp (DFunLike.congr_fun eq v)
theorem range (X : TopCat.{0}) (n : ℕ) : LinearMap.range (realize X n) = allC X n := by
  simpa only [full,Submodule.map_top] using image (fun _ : Cube X n => True)
def equiv (X : TopCat.{0}) (n : ℕ) : Cb X n ≃ₗ[ℚ] allC X n :=
  (LinearEquiv.ofInjective (realize X n) (inject X n)).trans (LinearEquiv.ofEq _ _ (range X n))
theorem mem (P : Cube X n → Prop) (c : Cb X n) : realize X n c ∈ chains P ↔ c ∈ sub P := by
  rw [← image]
  constructor
  · rintro ⟨v,hv,e⟩
    exact (inject X n e) ▸ hv
  · exact fun h => ⟨c,h,rfl⟩
theorem incl (x : X) (c : Cb X n) :
    realize X n c ∈ atC x n ↔ c ∈ sub (based x) := mem _ _
theorem filtered (p : C(X,B)) (x : X) (k : ℕ) (c : Cb X n) :
    realize X n c ∈ chains (fun u => based x u ∧ first p u k) ↔
      c ∈ sub (fun u => based x u ∧ first p u k) := mem _ _
end Standard.FreeCubes
