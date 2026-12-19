import Standard.WeakPull
noncomputable section
namespace Standard
open R6.SerreSpaces Filtration

theorem fibreCompactlyGenerated (f : Fibration) (ke : kSpace f.total) (hb : T2Space f.base) :
    kSpace (fibre f) := by
  letI := ke.1
  have h : IsClosed {u : f.total | f.p u = f.b} :=
    isClosed_eq f.p.continuous continuous_const
  have e := h.isClosedEmbedding_subtypeVal
  refine ⟨?_,?_⟩
  · change T2Space {u : f.total // f.p u = f.b}
    infer_instance
  · intro s hs
    apply e.isClosed_iff_image_isClosed.mpr
    apply ke.2
    intro K hk
    rw [← Set.image_inter_preimage]
    exact e.isClosedMap _ (hs _ (e.isCompact_preimage hk))

theorem finalCollapse (cw : CWApprox) (wi : WeakPull) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2) (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (tb : T2Space f.base) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0) : Collapse f.p x.val :=
  collapseE2 cw (weakFromPull wi) nn pos ss f x (fibreCompactlyGenerated f ke tb) hb el ne

theorem finalHalperin (cw : CWApprox) (wi : WeakPull) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2) : Conjecture := by
  intro f x ke kb _ _ hb el ne
  exact finalCollapse cw wi nn pos ss f x ke kb.1 hb el ne

theorem finalDifferentials (cw : CWApprox) (wi : WeakPull) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2) (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (tb : T2Space f.base) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0) :
    ∀ r i n (hr : 2 ≤ r), d (canonical f.p x.val) r i n hr = 0 :=
  (criterion (canonical f.p x.val)).mp (finalCollapse cw wi nn pos ss f x ke tb hb el ne)

theorem finalSurjective (cw : CWApprox) (wi : WeakPull) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2Restriction) (bc : BasedComparison)
    (f : Fibration) (x : fibre f) (ke : kSpace f.total) (tb : T2Space f.base)
    (hb : SimplyConnectedSpace f.base) (el : elliptic (fibre f))
    (ne : euler (fibre f) ≠ 0) (n : ℕ) :
    Function.Surjective (induced (inclusion f) n) :=
  fibreE2 cw (weakFromPull wi) nn pos ss bc f x (fibreCompactlyGenerated f ke tb) hb el ne n
end Standard
