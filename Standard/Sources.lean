import Standard.Literature
import Standard.FHT
import Standard.OneProduct

noncomputable section
namespace Standard
open R6.SerreSpaces Filtration Singular.Theta

/-- The two consequences of FHT Proposition 32.16 use the authors'
homology convention. The second page has one specified tensor product. -/
theorem halperinFHT (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.homEulerLaw)
    (pos : Singular.homPresentation iso) (s : Based.Homology) (ss : Based.serreProduct iso s) :
    Conjecture :=
  halperinSources cw wi iso (Singular.eulerLawIff.mp nn)
    ((Singular.presentationIff iso).mp pos) s ((Based.productIff iso s).mp ss)

/-- Both the geometric hypotheses and the conclusion use the paper's indices. -/
theorem collapseFHT (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.homEulerLaw)
    (pos : Singular.homPresentation iso) (s : Based.Homology) (ss : Based.serreProduct iso s)
    (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base) (kf : kSpace (fibre f))
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f))
    (hc : finiteFamily (Singular.S (fibre f)))
    (hp : ∀ y : fibre f, finiteFamily (ratPi (fibre f) y))
    (ne : Singular.chi (fibre f) ≠ 0) :
    ∀ r a b (hr : 2 ≤ r), d (canonical f.p x.val) r a (a+b) hr = 0 := by
  let c := cartan chain multiplicative iso
  have hf : finiteFamily (H (fibre f)) :=
    transferFinite (fun i => (c.e (fibre f) i).symm) hc
  have nz : Standard.euler (fibre f) ≠ 0 := by
    rw [Singular.chiTransfer c.toComparison]
    exact ne
  have result := halperinFHT cw wi iso nn pos s ss f x ke kb kf se sb ⟨sf,hf,hp⟩ nz
  exact fun r a b hr => (criterion (canonical f.p x.val)).mp result r a (a+b) hr
end Standard
