import FilteredPassage
namespace R6.CanonicalEdge
open FilteredPage FilteredPassage
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]
    (S : Data k C)

def exacts := (LinearMap.range S.D).comap (LinearMap.ker S.D).subtype
abbrev Coh := (LinearMap.ker S.D) ⧸ exacts S

theorem full (x : C) : x ∈ S.F 0 := by rw [S.full]; exact Submodule.mem_top

def closed : LinearMap.ker S.D →ₗ[k] Z S 2 0 :=
  (LinearMap.ker S.D).subtype.codRestrict _ fun x => by
    refine ⟨full S x.val,?_⟩
    change S.D x.val ∈ S.F (0+2)
    rw [LinearMap.mem_ker.mp x.property]
    exact zero_mem _

def edge : Coh S →ₗ[k] E S 2 0 :=
  (exacts S).liftQ ((cl S 2 0).comp (closed S)) (by
    intro x hx
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hx
    apply LinearMap.mem_ker.mpr
    apply (FilteredPage.trivial S 2 0 (closed S x)).mpr
    refine ⟨y,S.anti (show (0:ℤ)-2+1 ≤ 0 by decide) (full S y),?_⟩
    change x.val - S.D y ∈ S.F (0+1)
    rw [show S.D y = x.val from hy,sub_self]
    exact zero_mem _)

theorem kernel (u : Coh S) : edge S u = 0 ↔
    ∃ z : LinearMap.ker S.D, z.val ∈ S.F 1 ∧ (exacts S).mkQ z = u := by
  constructor
  · obtain ⟨x,rfl⟩ := (exacts S).mkQ_surjective u
    intro h
    obtain ⟨y,_,hy⟩ := (FilteredPage.trivial S 2 0 (closed S x)).mp h
    let b : LinearMap.ker S.D := ⟨S.D y,LinearMap.mem_ker.mpr (S.sq y)⟩
    have hb : (exacts S).mkQ b = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (show ∃ t, S.D t = b.val from ⟨y,rfl⟩)
    refine ⟨x-b,by simpa only [zero_add] using (show x.val-S.D y ∈ S.F (0+1) from hy),?_⟩
    rw [map_sub,hb,sub_zero]
  · rintro ⟨z,hz,rfl⟩
    apply (FilteredPage.trivial S 2 0 (closed S z)).mpr
    refine ⟨0,zero_mem _,?_⟩
    rw [map_zero,sub_zero,zero_add]
    exact hz

def NoOut : Prop := ∀ n : ℕ, outD S (n+2) 0 = 0

theorem improve (zero : NoOut S) (n : ℕ) (x : C) (hx : S.D x ∈ S.F (n+2)) :
    ∃ y ∈ S.F 1, S.D (x-y) ∈ S.F (↑(n+1 : ℕ)+2) := by
  let r : ℤ := n+2
  let z : Z S r 0 := ⟨x,full S x,by rw [zero_add]; exact hx⟩
  have hd : outD S r 0 (cl S r 0 z) = 0 := by rw [zero n]; rfl
  obtain ⟨y,hy,he⟩ := (FilteredPage.trivial S r (0+r) (onZ S rfl z)).mp hd
  rw [add_sub_cancel_right,zero_add] at hy
  refine ⟨y,hy,?_⟩
  rw [map_sub,show (↑(n+1 : ℕ)+2 : ℤ) = 0+r+1 by dsimp [r]; omega]
  exact he

theorem lift (zero : NoOut S) (x : Z S 2 0) (n : ℕ) :
    ∃ y, x.val-y ∈ S.F 1 ∧ S.D y ∈ S.F (n+2) := by
  induction n with
  | zero =>
    refine ⟨x.val,by simp,?_⟩
    exact x.property.2
  | succ n ih =>
    obtain ⟨z,hz,h⟩ := ih
    obtain ⟨y,hy,he⟩ := improve S zero n z h
    exact ⟨z-y,by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact (S.F 1).add_mem hz hy,he⟩

/-- A finite degree truncation fixing the given representative. The cutoff
may depend on x. The two maps act in the source and target degrees of D. -/
def Bounded : Prop := ∀ x : Z S 2 0, ∃ (n : ℕ) (a b : C →ₗ[k] C),
  a x.val = x.val ∧ (∀ y ∈ S.F 1, a y ∈ S.F 1) ∧
  (∀ y, S.D (a y) = b (S.D y)) ∧ ∀ y ∈ S.F (n+2), b y = 0

theorem surjective (zero : NoOut S) (bound : Bounded S) :
    Function.Surjective (edge S) := by
  intro u
  obtain ⟨x,rfl⟩ := onto S 2 0 u
  obtain ⟨n,a,b,fix,keep,chain,cut⟩ := bound x
  obtain ⟨y,hy,hd⟩ := lift S zero x n
  let z : LinearMap.ker S.D := ⟨a y,LinearMap.mem_ker.mpr ((chain y).trans (cut _ hd))⟩
  refine ⟨(exacts S).mkQ z,?_⟩
  change cl S 2 0 (closed S z) = cl S 2 0 x
  symm
  rw [← sub_eq_zero,← map_sub,FilteredPage.trivial]
  refine ⟨0,zero_mem _,?_⟩
  rw [map_zero,sub_zero,zero_add]
  have h := keep _ hy
  rw [map_sub,fix] at h
  exact h
end
end R6.CanonicalEdge
