import Standard.Paper
import Standard.SerreEquivalence
noncomputable section
namespace QuotientCheck
open Standard R6.SerreSpaces Coeff Based
/-- Expand the domain, codomain and quantifiers independently of both
Serre interfaces. Each product is formed in the actual fixed-vertex page. -/
def printed : Prop :=
  ∀ (f : Fibration) (x : fibre f), PathConnectedSpace (fibre f) →
    SerreLifting.ConditionR f.p → ∀ h : SimplyConnectedSpace f.base,
    ∃ (S : ∀ q, System f.b (HV x q))
      (e : ∀ p q, Vertex.page f.p x.val 2 p (p+q) ≃ₗ[ℚ]
        (localCycles (S q) p ⧸ cob (S q) p)),
    ∀ p q r s (u : Vertex.page f.p x.val 2 p (p+q))
      (v : Vertex.page f.p x.val 2 r (r+s)),
      e (p+r) (q+s) (SerreQuotient.shift f x
        (show (p+q)+(r+s) = (p+r)+(q+s) by omega)
        (Vertex.product f.p x.val 2 p r (p+q) (r+s) u v)) =
        (-1:ℚ)^(q*r) • localMul h S p q r s (e p q u) (e r s v)

theorem statement : printed ↔ SerreQuotient.source := Iff.rfl

theorem conversion : printed ↔ SerreEight.source :=
  statement.trans SerreQuotient.equivalent

theorem endpoint (cw : CWApprox) (wi : Singular.Hatcher)
    (iso : Singular.Theta.Isomorphism Singular.Theta.chain)
    (nn : Singular.homEulerLaw) (pos : Singular.homPresentation iso)
    (sv : FreeCubes.fixedVertices) (ss : printed) : Conjecture :=
  halperinPaper cw wi iso nn pos sv (statement.mp ss)

#print QuotientCheck.printed
#print axioms statement
#print axioms conversion
#print axioms endpoint
#print axioms Standard.Coeff.uniqueClass
#print axioms Standard.VectorCup.globalRule
end QuotientCheck
