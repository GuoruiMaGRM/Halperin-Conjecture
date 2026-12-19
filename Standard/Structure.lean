import Standard.Cup
import RationalProfile

noncomputable section
namespace Standard
open R6.RationalProfile

def kSpace (X : TopCat.{0}) : Prop :=
  T2Space X ∧ ∀ s : Set X, (∀ K : Set X, IsCompact K → IsClosed (s ∩ K)) → IsClosed s

variable {X Y : TopCat.{0}}
def profile (A : Total X) (x : X) : Profile where
  H := A.A
  G := A.G
  pi := ratPi X x

def degreeIso (A : Total X) (n : ℕ) : H X n ≃ₗ[ℚ] A.G n := by
  rw [A.natG]
  exact LinearEquiv.ofInjective (A.inc n) (A.inj n)

theorem euler_eq (A : Total X) (x : X) : euler X = chi (profile A x) := by
  unfold euler chi
  apply congrArg finsum
  funext i
  rw [(degreeIso A i).finrank_eq]
  rfl

theorem transferFinite {U V : ℕ → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
    (e : ∀ i, U i ≃ₗ[ℚ] V i) (h : finiteFamily U) : finiteFamily V := by
  obtain ⟨hf,N,hN⟩ := h
  refine ⟨fun i => ?_,N,fun i hi => ?_⟩
  · letI := hf i
    exact Module.Finite.of_surjective (e i).toLinearMap (e i).surjective
  · letI := hN i hi
    exact (e i).symm.injective.subsingleton

/-- Only the standard CW approximation for a connected, simply connected
Hausdorff k-space is requested. -/
def CWApprox : Prop :=
  ∀ X : TopCat.{0}, kSpace X → SimplyConnectedSpace X →
    ∃ (Y : TopCat.{0}) (c : C(Y,X)), cellular Y ∧ weak c

/-- The pointwise rational homotopy isomorphisms and the graded algebra
isomorphism induced by pullback on cubical cocycles. -/
def WeakInvariant : Prop :=
  ∀ (X Y : TopCat.{0}) (c : C(Y,X)), kSpace X → SimplyConnectedSpace X →
    cellular Y → weak c → SimplyConnectedSpace Y ∧
    ∃ (A : Total X) (B : Total Y) (e : A.A ≃ₐ[ℚ] B.A),
      (∀ i a, e a ∈ B.G i ↔ a ∈ A.G i) ∧
      (∀ n (z : cycles X n), e (A.inc n (cls z)) = B.inc n (cls (restrictCycle c z))) ∧
      ∀ y : Y, ∀ i, Nonempty (ratPi Y y i ≃ₗ[ℚ] ratPi X (c y) i)

def Nonnegative : Prop :=
  ∀ X : TopCat.{0}, cellular X → elliptic X → 0 ≤ euler X

def Positive : Prop :=
  ∀ X : TopCat.{0}, cellular X → elliptic X → 0 < euler X →
    ∀ (A : Total X) (x : X), Nonempty (Presentation (profile A x))

theorem obtainPresentation (cw : CWApprox) (wi : WeakInvariant)
    (nn : Nonnegative) (pos : Positive) (kx : kSpace X) (el : elliptic X)
    (ne : euler X ≠ 0) :
    ∃ (A : Total X) (x : X), Nonempty (Presentation (profile A x)) := by
  obtain ⟨Y,c,cy,w⟩ := cw X kx el.1
  obtain ⟨sy,A,B,e,eg,_,eh⟩ := wi X Y c kx el.1 cy w
  let change (y : Y) : Change (profile A (c y)) (profile B y) :=
    ⟨e,eg,fun i => (eh y i).some⟩
  obtain ⟨y⟩ := w.1.nonempty
  have hc (n : ℕ) : H X n ≃ₗ[ℚ] H Y n :=
    (degreeIso A n).trans ((onGrade (change y) n).trans (degreeIso B n).symm)
  have ey : elliptic Y :=
    ⟨sy,transferFinite hc el.2.1, fun b =>
      transferFinite (fun i => (eh b i).some.symm) (el.2.2 (c b))⟩
  have eq : euler X = euler Y := by
    rw [euler_eq A (c y),euler_eq B y,R6.RationalProfile.euler (change y)]
  have ny : euler Y ≠ 0 := eq ▸ ne
  obtain ⟨p⟩ := pos Y cy ey (lt_of_le_of_ne (nn Y cy ey) (Ne.symm ny)) B y
  exact ⟨A,c y,⟨descend (change y) p⟩⟩
end Standard
