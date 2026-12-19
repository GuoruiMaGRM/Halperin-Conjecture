import Standard.Structure
import Standard.Differential
import SerreSpaces

noncomputable section
namespace Standard
open R6 R6.SerreSpaces R6.RationalProfile R6.SerrePage R6.MeierCollapse
open scoped TensorProduct
open Filtration

/-- Total page coordinates must faithfully represent the specified cubical
quotients. Neither the kernels nor the differential may be chosen freely. -/
structure Pages (f : Fibration) (x : fibre f) where
  P : (k : ℕ) → Page ℚ k
  step : ∀ k, Passage (P k) (P (k+1))
  put : ∀ k i n, E f.p x.val (k+2) i n →ₗ[ℚ] (P k).E
  inject : ∀ k i n, Function.Injective (put k i n)
  span : ∀ k, Submodule.span ℚ {z : (P k).E | ∃ i n v, put k i n v = z} = ⊤
  vertical : ∀ (k i n : ℕ) v, put k i n v ∈ (P k).V ((n:ℤ)-i)
  parity : ∀ k i n v, (P k).sign (put k i n v) = ((-1 : ℚ)^n) • put k i n v
  differential : ∀ k i n v,
    (P k).d (put k i n v) =
      put k (i+(k+2)) (n+1) (d (canonical f.p x.val) (k+2) i n (by omega) v)
  next : ∀ k i n (z : Z f.p x.val (k+2) i n) (w : Z f.p x.val (k+1+2) i n),
    z.val = w.val →
    ∃ h : (P k).d (put k i n (q f.p x.val (k+2) i n z)) = 0,
      (step k).cls ⟨_,h⟩ = put (k+1) i n (q f.p x.val (k+1+2) i n w)

variable {f : Fibration} {x : fibre f}
theorem detect (U : Pages f x) (h : ∀ k, (U.P k).d = 0) :
    Collapse f.p x.val := by
  apply (criterion (canonical f.p x.val)).mpr
  intro r i n hr
  obtain ⟨k,hk⟩ : ∃ k, r = k+2 := ⟨r-2,by omega⟩
  subst r
  apply LinearMap.ext
  intro v
  apply U.inject k (i+(k+2)) (n+1)
  rw [← U.differential,h]
  exact (map_zero _).symm

abbrev FPres (A : Total (fibre f)) (a : fibre f) := Presentation (profile A a)

abbrev Comparison (U : Pages f x) (B : Total f.base) (A : Total (fibre f))
    (a : fibre f) (p : FPres A a) :=
  letI : CommRing A.A := commRing p
  Meier.Second B.A A.G (U.P 0)

/-- Classical multiplicative Serre theorem, in the simply connected case.
Only the existence of a realization is required. -/
def SerreTheorem : Prop :=
  ∀ (f : Fibration) (x : fibre f), SimplyConnectedSpace f.base →
    SimplyConnectedSpace (fibre f) → finiteFamily (H (fibre f)) →
    ∀ (A : Total (fibre f)) (a : fibre f) (p : FPres A a),
    ∃ (U : Pages f x) (B : Total f.base), Nonempty (Comparison U B A a p)

/-- The edge assertion is requested with the comparison that identifies
the zero column, never for every possible comparison. -/
def SerreWithEdge : Prop :=
  ∀ (f : Fibration) (x : fibre f), SimplyConnectedSpace f.base →
    SimplyConnectedSpace (fibre f) → finiteFamily (H (fibre f)) →
    ∀ (A : Total (fibre f)) (a : fibre f) (p : FPres A a),
    ∃ (U : Pages f x) (B : Total f.base) (C : Comparison U B A a p),
      letI : CommRing A.A := commRing p
      ∀ n (z : Standard.cycles (fibre f) n),
        Permanent U.step (C.e (1 ⊗ₜ[ℚ] A.inc n (cls z))) →
          ∃ w : Standard.cycles f.total n, cls (restrictCycle (inclusion f) w) = cls z

theorem forgetEdge (se : SerreWithEdge) : SerreTheorem := by
  intro f x b s h A a p
  obtain ⟨U,B,C,_⟩ := se f x b s h A a p
  exact ⟨U,B,⟨C⟩⟩

def Conjecture : Prop :=
  ∀ (f : Fibration) (x : fibre f), kSpace f.total → kSpace f.base →
    kSpace (fibre f) → SimplyConnectedSpace f.total → SimplyConnectedSpace f.base →
    elliptic (fibre f) → Standard.euler (fibre f) ≠ 0 → Collapse f.p x.val

theorem collapseAt (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreTheorem) (f : Fibration) (x : fibre f)
    (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : Standard.euler (fibre f) ≠ 0) : Collapse f.p x.val := by
  obtain ⟨A,a,⟨p⟩⟩ := obtainPresentation cw wi nn pos kf el ne
  obtain ⟨U,B,⟨C⟩⟩ := ss f x hb el.1 el.2.1 A a p
  letI : CommRing A.A := commRing p
  letI : Module.Finite ℚ A.A := A.finite el.2.1
  exact detect U (Meier.collapse U.step C p.e p.graded p.ev p.hom p.wp p.pos)

theorem halperin (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreTheorem) : Conjecture := by
  intro f x _ _ kf _ hb el ne
  exact collapseAt cw wi nn pos ss f x kf hb el ne

theorem restriction (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (se : SerreWithEdge) (f : Fibration) (x : fibre f)
    (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : Standard.euler (fibre f) ≠ 0) : Onto (inclusion f) := by
  obtain ⟨A,a,⟨p⟩⟩ := obtainPresentation cw wi nn pos kf el ne
  obtain ⟨U,B,C,edge⟩ := se f x hb el.1 el.2.1 A a p
  letI : CommRing A.A := commRing p
  letI : Module.Finite ℚ A.A := A.finite el.2.1
  intro n z
  exact edge n z (Meier.everyClass U.step C p.e p.graded p.ev p.hom p.wp p.pos _)
end Standard
