import Standard.Serre
import Standard.Lifting
namespace Standard
open R6.SerreSpaces Filtration
noncomputable section

/-- Existence and vanishing on the specified quotient, including
well-definedness of the displayed differential. -/
theorem allDifferentials (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreTheorem) (f : Fibration) (x : fibre f)
    (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0) :
    ∀ r i n (hr : 2 ≤ r), d (canonical f.p x.val) r i n hr = 0 :=
  (criterion (canonical f.p x.val)).mp (collapseAt cw wi nn pos ss f x kf hb el ne)

/-- A conclusion in raw cochains, free of page models and presentations. -/
theorem correct (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreTheorem) (f : Fibration) (x : fibre f)
    (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0)
    (r i n : ℕ) (hr : 2 ≤ r) (z : Raw f.total n)
    (hz : z ∈ F f.p x.val i n)
    (hd : delta f.total n z ∈ F f.p x.val (i+r : ℕ) (n+1)) :
    ∃ y ∈ F f.p x.val ((i:ℤ)+1) n,
      delta f.total n (z-y) ∈ F f.p x.val ((i:ℤ)+r+1) (n+1) :=
  (correction r i n z).mp (collapseAt cw wi nn pos ss f x kf hb el ne r i n hr ⟨z,hz,hd⟩)

/-- A witness against collapse obstructs every proposed vanishing realization. -/
theorem reflects {f : Fibration} {x : fibre f} (U : Pages f x)
    (bad : ¬ Collapse f.p x.val) : ∃ k, (U.P k).d ≠ 0 := by
  by_contra! h
  exact bad (detect U h)

theorem higherSupport {X : TopCat.{0}} (h : finiteFamily (H X)) :
    (Function.support (fun n => (-1 : ℤ)^n * (Module.finrank ℚ (H X n) : ℤ))).Finite := by
  obtain ⟨_,N,hN⟩ := h
  apply (Finset.range N).finite_toSet.subset
  intro i hi
  by_contra e
  have hle : N ≤ i := le_of_not_gt (by simpa using e)
  letI := hN i hle
  exact hi (by simp [Module.finrank_zero_of_subsingleton])

/-- Algebraic consistency of the graded coordinates in every degree. -/
theorem degreeFinite {X : TopCat.{0}} (A : Total X) (h : finiteFamily (H X)) (n : ℕ) :
    Module.Finite ℚ (A.G n) ∧
    Module.finrank ℚ (A.G n) = Module.finrank ℚ (H X n) := by
  letI := h.1 n
  exact ⟨Module.Finite.of_surjective (degreeIso A n).toLinearMap (degreeIso A n).surjective,
    (degreeIso A n).finrank_eq.symm⟩
end
end Standard

namespace Standard
open R6.SerreSpaces Filtration
theorem closedLift (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreTheorem) (f : Fibration) (x : fibre f)
    (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0) : Lift f.p x.val :=
  liftCriterion.mp (collapseAt cw wi nn pos ss f x kf hb el ne)
end Standard
