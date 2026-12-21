import Standard.Sources
import Standard.Change
import Standard.TotalFinite
import Standard.FreeBoundary
import Standard.FromSerre
import Standard.SerreQuotient
noncomputable section
namespace Standard
open R6.SerreSpaces Singular.Theta Filtration

theorem atEveryPoint {X : TopCat.{0}} (hc : PathConnectedSpace X) (x : X)
    (h : Module.Finite ℚ (DirectSum ℕ (ratPi X x))) (y : X) :
    finiteFamily (ratPi X y) := by
  obtain ⟨p⟩ := hc.joined x y
  exact transferFinite (Collar.changeRat p) ((finiteDirect _).mp h)

/-- The fourth and fifth inputs are the two homological consequences of
FHT 32.16. The last two use free cubes and local coefficients. -/
theorem halperinPaper (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.homEulerLaw)
    (pos : Singular.homPresentation iso) (sv : FreeCubes.fixedVertices)
    (ss : SerreQuotient.source) : Conjecture :=
  halperinFHT cw wi iso nn pos (FreeCubes.transport sv)
    (SerreEight.propositionEight (SerreQuotient.toCycles ss) iso (FreeCubes.transport sv))

/-- The fibre is the actual inverse image. Total dimensions are taken on
direct sums, and rational homotopy is tested at just the indicated point. -/
theorem collapsePaper (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.homEulerLaw)
    (pos : Singular.homPresentation iso) (sv : FreeCubes.fixedVertices)
    (ss : SerreQuotient.source) (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base)
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f))
    (hc : Module.Finite ℚ (DirectSum ℕ (Singular.S (fibre f))))
    (hp : Module.Finite ℚ (DirectSum ℕ (ratPi (fibre f) x)))
    (ne : Singular.chi (fibre f) ≠ 0) :
    ∀ r a b (hr : 2 ≤ r), d (canonical f.p x.val) r a (a+b) hr = 0 := by
  have kf := fibreCompactlyGenerated f ke kb.1
  let c := cartan chain multiplicative iso
  have hf : finiteFamily (H (fibre f)) :=
    transferFinite (fun i => (c.e (fibre f) i).symm) ((finiteDirect _).mp hc)
  have nz : Standard.euler (fibre f) ≠ 0 := by
    rw [Singular.chiTransfer c.toComparison]
    exact ne
  have result := halperinPaper cw wi iso nn pos sv ss f x ke kb kf se sb
    ⟨sf,hf,atEveryPoint (inferInstance) x hp⟩ nz
  exact fun r a b hr => (criterion (canonical f.p x.val)).mp result r a (a+b) hr
end Standard
