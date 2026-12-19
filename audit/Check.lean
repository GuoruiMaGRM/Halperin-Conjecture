import Standard.Transport
import Statements
import BranchTheorem

open Standard R6.SerreSpaces Standard.Filtration

-- Check the seven inputs and the conclusion independently of the named abbreviation.
example (h : Ordinary.Associative) (cw : CWApprox)
    (wi : Singular.Hatcher) (cs : Nonempty Singular.CartanSerre)
    (nn : Singular.EulerLaw) (pos : Singular.StructureLaw) (ss : Vertex.Serre h)
    (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base) (kf : kSpace (fibre f))
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f)) (hc : finiteFamily (H (fibre f)))
    (hp : ∀ y : fibre f, finiteFamily (ratPi (fibre f) y))
    (ne : Standard.euler (fibre f) ≠ 0) :
    ∀ r i n (hr : 2 ≤ r), d (canonical f.p x.val) r i n hr = 0 := by
  apply (criterion (canonical f.p x.val)).mp
  exact halperinLiterature h cw wi cs nn pos ss f x ke kb kf se sb ⟨sf,hc,hp⟩ ne

#print Standard.halperinLiterature
#print Standard.Conjecture
#print Standard.Singular.Comparison
#print Standard.Singular.CartanSerre
#print Standard.Vertex.Second
#print axioms Standard.halperinLiterature
#print axioms R6.Statements.mainA
#print axioms R6.BranchTheorem.tame
#print axioms R6.Statements.mainB
