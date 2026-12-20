import Standard.SerreBridge
import Standard.Presentation
import Standard.Associativity
import Standard.SimplexSquared

noncomputable section
namespace Standard
open R6.SerreSpaces Filtration Singular.Theta

/-- Separate the fixed-vertex assertion of p. 444 from Proposition 8. -/
theorem halperinSources (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.EulerLaw)
    (pos : Singular.Presentation (Singular.classAssoc iso) iso) (s : Based.Homology) (ss : Based.prop8 s) :
    Conjecture :=
  halperin1951 (Singular.classAssoc iso) cw wi ⟨cartan chain multiplicative iso⟩ nn
    (Singular.structureFromPresentation (Singular.classAssoc iso) iso pos) (Based.toSerre (Singular.classAssoc iso) s ss)

/-- Singular finiteness and Euler characteristic in the hypotheses.
The conclusion concerns the actual maps in column a and total degree a+b. -/
theorem collapseFromSources (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.EulerLaw)
    (pos : Singular.Presentation (Singular.classAssoc iso) iso) (s : Based.Homology) (ss : Based.prop8 s)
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
  have result := halperinSources cw wi iso nn pos s ss f x ke kb kf se sb ⟨sf,hf,hp⟩ nz
  exact fun r a b hr => (criterion (canonical f.p x.val)).mp result r a (a+b) hr
end Standard
