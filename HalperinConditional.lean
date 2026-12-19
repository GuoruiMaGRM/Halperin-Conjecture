import SerreInputs
namespace R6.HalperinConditional
open RationalProfile SerreSpaces SerreInputs
noncomputable section

/-- Full rational cohomology of the base need not be finite dimensional. -/
def Conjecture (T : Theory) (s : ∀ f, Series T f) : Prop :=
  ∀ f : Fibration, SimplyConnectedSpace f.total → SimplyConnectedSpace f.base →
    Elliptic T (fibre f) → chi (T.Q (fibre f)) ≠ 0 → Collapse (s f)

variable (T : Theory) (cw : CWApproximation T) (weak : WeakInvariance T)
    (nonneg : EulerNonnegative T) (fht : PositiveStructure T)
    (s : ∀ f, Series T f) (second : SecondPage T s)
include cw weak nonneg fht second

theorem orientable (f : Fibration) (h : Orientable (s f))
    (ell : Elliptic T (fibre f)) (ne : chi (T.Q (fibre f)) ≠ 0) :
    Collapse (s f) := by
  obtain ⟨p⟩ := presentation T cw weak nonneg fht _ ell ne
  exact vanish (s f) ell p (second f ell h p)

/-- The conjecture in the supplied interpretation of rational invariants and
Serre pages. The edge-image theorem is not a premise. -/
theorem halperin : Conjecture T s := by
  intro f _ hb ell ne
  exact orientable T cw weak nonneg fht s second f (trivialAction (s f) hb) ell ne

theorem allDifferentials (f : Fibration) (hb : SimplyConnectedSpace f.base)
    (ell : Elliptic T (fibre f)) (ne : chi (T.Q (fibre f)) ≠ 0)
    (n : ℕ) (x : ((s f).P n).E) : ((s f).P n).d x = 0 := by
  have h := orientable T cw weak nonneg fht s second f (trivialAction (s f) hb) ell ne
  rw [h n]
  rfl

theorem edgeOrientable (edge : EdgeImage T s second)
    (f : Fibration) (h : Orientable (s f))
    (ell : Elliptic T (fibre f)) (ne : chi (T.Q (fibre f)) ≠ 0) :
    Onto T f := by
  obtain ⟨p⟩ := presentation T cw weak nonneg fht _ ell ne
  intro x
  exact (edge f ell h p x).mpr (survive (s f) ell p (second f ell h p) _)

theorem restriction (edge : EdgeImage T s second)
    (f : Fibration) (hb : SimplyConnectedSpace f.base)
    (ell : Elliptic T (fibre f)) (ne : chi (T.Q (fibre f)) ≠ 0) :
    Function.Surjective (T.pull (inclusion f)) :=
  edgeOrientable T cw weak nonneg fht s second edge f (trivialAction (s f) hb) ell ne
end
end R6.HalperinConditional
