import C7
import Standard.Paper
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

namespace ExplicitC7
open R6 MvPolynomial
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
local notation "L" => (Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))

-- Independent statement of the numerical case, with the pairing and divisibility expanded.
theorem numericCase (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (hd : O.Nodup) (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f)))
    (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin)
    (m r : ℕ) (_hr : 1 ≤ r)
    (hm : L * (match (generalizing := false) O with
      | _::i::_::_ => L * (∑ j, ((d j : ℤ) - (w j : ℤ))).toNat / (2*d i)
      | _ => 0) ≤ p^m) (hn : L ≤ p^r)
    (G : ℕ → Set S)
    (gen : ∀ P i l, O = P ++ i::l → Ideal.span (G P.length) = (Ideal.ofList (P.map f)).radical)
    (last : G O.length = Set.range X)
    (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i :: l)
    (u : σ → S ⧸ Ideal.ofList (P.map f)) :
    let π := Ideal.Quotient.mk (Ideal.ofList (P.map f))
    let pair := fun b : S => ∑ j, (π (pderiv j b))^(p^(m+r)) * u j
    pair (f i) = 0 → (∀ g ∈ G P.length, pair g = 0) →
      ∀ b ∈ G (P.length+1), π (f i) ∣ pair b := by
  rw [← C7.socleInt hom wp pos fin,Int.toNat_natCast] at hm
  have hh : L * C7.height O w d L ≤ p^m := by
    unfold C7.height
    exact hm
  exact C7.propositionC7 hom wp pos all hd fin order geo (.inl hh) (.inl hn) G gen last P i l e u
#print axioms numericCase
theorem roundedCase (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (hd : O.Nodup) (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f)))
    (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin)
    {I : Type} [Fintype I] (b : I → S) (a : I → ℕ)
    (B : Basis I k (S ⧸ Ideal.span (Set.range f)))
    (hb : ∀ j, IsWeightedHomogeneous w (b j) (a j))
    (be : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range f)) (b j) = B j)
    (m r : ℕ)
    (hm : L * (match (generalizing := false) O with
      | _::i::_::_ => ∑ j, a j / d i
      | _ => 0) ≤ p^m) (hn : L ≤ p^r)
    (G : ℕ → Set S)
    (gen : ∀ P i l, O = P ++ i::l → Ideal.span (G P.length) = (Ideal.ofList (P.map f)).radical)
    (last : G O.length = Set.range X)
    (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i :: l)
    (u : σ → S ⧸ Ideal.ofList (P.map f)) :
    let π := Ideal.Quotient.mk (Ideal.ofList (P.map f))
    let pair := fun b : S => ∑ j, (π (pderiv j b))^(p^(m+r)) * u j
    pair (f i) = 0 → (∀ g ∈ G P.length, pair g = 0) →
      ∀ b ∈ G (P.length+1), π (f i) ∣ pair b := by
  have hh : L * C7.sharpHeight O d a ≤ p^m := by
    unfold C7.sharpHeight
    exact hm
  exact C7.propositionC7Sharp hom wp pos all hd fin order geo b a B hb be
    (.inl hh) (.inl hn) G gen last P i l e u
#print axioms roundedCase
#print R6.C7.sharpHeight
#check R6.C7.sharpHeight_le
#check R6.C7.propositionC7Sharp
#check R6.C7.simultaneousSharp
#print axioms R6.C7.simultaneousSharp

end ExplicitC7
#check R6.C7.propositionC7
#check R6.C7.simultaneous
#print R6.C7.NormalStages
#print R6.C7.NilTest
#print R6.C7.Conductor
#print R6.C7.height
#print R6.C7.socle
#print R6.Transition.Pass
#print R6.Concrete.pairing
#print axioms R6.C7.propositionC7

namespace NormalC7
open R6 MvPolynomial
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
-- With normality and the two adjacent nilpotence tests, no numerical bound is passed.
theorem normalCase (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (hd : O.Nodup) (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
    (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin)
    (r : ℕ) (_hr : 1 ≤ r)
    (norm : ∀ P i l (e : O = P ++ i::l), l ≠ [] →
      ∀ z ∈ ReducedFibre.closure ((StageChoice.chosen hom pos
  (HomogeneousRegular.regular hom wp pos all hd fin) (Terminal.coordinateNil hom wp all fin)) P i l e),
        ∃ y ∈ ((StageChoice.chosen hom pos
  (HomogeneousRegular.regular hom wp pos all hd fin) (Terminal.coordinateNil hom wp all fin)) P i l e).R, z = TwoStep.red ((StageChoice.chosen hom pos
  (HomogeneousRegular.regular hom wp pos all hd fin) (Terminal.coordinateNil hom wp all fin)) P i l e) y)
    (kill : ∀ P i l (e : O = P ++ i::l), ∀ z : ((StageChoice.chosen hom pos
  (HomogeneousRegular.regular hom wp pos all hd fin) (Terminal.coordinateNil hom wp all fin)) P i l e).T, IsNilpotent z → z^(p^r) = 0)
    (G : ℕ → Set S) (gen : LocalPass.Generators O f G) (last : G O.length = Set.range X) :
    ∀ P i l, O = P ++ i::l →
      Transition.Pass (P.map f) (p^r) (f i) (G P.length) (G (P.length+1)) := by
  have v := C7.propositionC7 hom wp pos all hd fin order geo
    (p:=p) (m:=0) (r:=r) (.inr norm) (.inr kill) G gen last
  rw [Nat.zero_add] at v
  exact v
#print axioms normalCase
end NormalC7
#print R6.LocalPass.Criterion
#print R6.LocalBasis.Separable
#print R6.LocalPass.Generators

-- Paper-facing checks. These are consumers of the public endpoints.
namespace PaperAudit
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000
open R6 MvPolynomial
variable {k σ : Type} [Field k] [Fintype σ] {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
local notation "A" => (MvPolynomial σ k ⧸ Ideal.span (Set.range f))
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (wp : ∀ i, 0 < w i)
    (pos : ∀ i, 0 < d i) (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
include hom wp pos fin

theorem characteristicZero [CharZero k] (s : ℕ) (hs : 0 < s) (D : Derivation k A A)
    (low : ∀ (m : ℤ) (x : A), Concrete.grade w (Ideal.span (Set.range f)) m x →
      Concrete.grade w (Ideal.span (Set.range f)) (m-s) (D x)) : D = 0 :=
  Statements.mainA hom wp pos fin s hs D ((Statements.equivalent s D).mpr low)

theorem characteristicPositive {p : ℕ} [CharP k p] (hp : Module.finrank k A < p)
    (s : ℕ) (hs : 0 < s) (D : Derivation k A A)
    (low : ∀ (m : ℤ) (x : A), Concrete.grade w (Ideal.span (Set.range f)) m x →
      Concrete.grade w (Ideal.span (Set.range f)) (m-s) (D x)) : D = 0 := by
  have lt : (∏ i, (d i : ℚ)) / (∏ i, (w i : ℚ)) < (p : ℚ) := by
    rw [← LengthFormula.ratio hom wp pos fin]
    exact_mod_cast hp
  exact Statements.mainB hom wp pos fin lt s hs D ((Statements.equivalent s D).mpr low)
end PaperAudit

-- Both cohomological hypotheses now use ordinary singular simplices.
-- The bidegree (a,b) is column a and total degree a+b.
theorem collapseFromSingular (h : Ordinary.Associative) (cw : CWApprox)
    (wi : Singular.Hatcher) (cs : Nonempty Singular.CartanSerre)
    (nn : Singular.EulerLaw) (pos : Singular.StructureLaw) (ss : Serre1951 h)
    (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base) (kf : kSpace (fibre f))
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f))
    (hc : finiteFamily (Singular.S (fibre f)))
    (hp : ∀ y : fibre f, finiteFamily (ratPi (fibre f) y))
    (ne : Singular.chi (fibre f) ≠ 0) :
    ∀ r a b (hr : 2 ≤ r), d (canonical f.p x.val) r a (a+b) hr = 0 := by
  obtain ⟨c⟩ := cs
  have hf : finiteFamily (H (fibre f)) :=
    transferFinite (fun i => (c.e (fibre f) i).symm) hc
  have nz : Standard.euler (fibre f) ≠ 0 := by
    rw [Singular.chiTransfer c.toComparison]
    exact ne
  have result := halperin1951 h cw wi ⟨c⟩ nn pos ss f x ke kb kf se sb ⟨sf,hf,hp⟩ nz
  exact fun r a b hr => (criterion (canonical f.p x.val)).mp result r a (a+b) hr
#print axioms PaperAudit.characteristicZero
#print axioms PaperAudit.characteristicPositive
#print axioms collapseFromSingular
#check collapseFromSingular

#print Standard.Serre1951
#print Standard.SerreLifting.ConditionR
#print axioms Standard.halperin1951

-- A second consumer with the seven explicit source arguments.
open Standard.Singular.Theta in
example (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.EulerLaw)
    (pos : Singular.Presentation (Singular.classAssoc iso) iso) (s : Based.Homology) (ss : Based.prop8 s)
    (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base) (kf : kSpace (fibre f))
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f))
    (hc : finiteFamily (Singular.S (fibre f)))
    (hp : ∀ y : fibre f, finiteFamily (ratPi (fibre f) y))
    (ne : Singular.chi (fibre f) ≠ 0) :
    ∀ r a b (hr : 2 ≤ r), d (canonical f.p x.val) r a (a+b) hr = 0 :=
  collapseFromSources cw wi iso nn pos s ss f x ke kb kf se sb sf hc hp ne

#check halperinSources
#check collapseFromSources
#print axioms halperinSources
#print axioms collapseFromSources
#print Singular.Theta.Isomorphism
#print Singular.Presentation
#print Based.Homology
#print Based.prop8
#print Based.TensorDescription
#print Based.tensorCup
#check Based.plain_pure
#check Based.independent
#check Singular.boundaryClosed
#check Singular.formula
#check Singular.classAssoc
#check Singular.AW.associative

-- Check the paper-facing result using exactly the two homology-based
-- statements from FHT and one fixed second-page multiplication.
open Standard.Singular.Theta in
example (cw : CWApprox)
    (wi : Singular.Hatcher) (iso : Isomorphism chain) (nn : Singular.homEulerLaw)
    (pos : Singular.homPresentation iso) (s : Based.Homology) (ss : Based.serreProduct iso s)
    (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base) (kf : kSpace (fibre f))
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f))
    (hc : finiteFamily (Singular.S (fibre f)))
    (hp : ∀ y : fibre f, finiteFamily (ratPi (fibre f) y))
    (ne : Singular.chi (fibre f) ≠ 0) :
    ∀ r a b (hr : 2 ≤ r), d (canonical f.p x.val) r a (a+b) hr = 0 :=
  collapseFHT cw wi iso nn pos s ss f x ke kb kf se sb sf hc hp ne

#check halperinFHT
#check collapseFHT
#print axioms halperinFHT
#print axioms collapseFHT
#print Singular.Chains
#print Singular.boundary
#print Singular.Homology
#check Singular.duality
#check Singular.finiteTotal
#check Singular.eulerEquality
#print Singular.homEll
#print Singular.homEulerLaw
#print Singular.homPresentation
#print Based.serreProduct
#print Based.SingleProduct
#check ProductUniqueness.testOne
#check ProductUniqueness.uniqueSingular
#check Singular.canonicalProduct

-- The singular comparison does not require any of the seven inputs.
namespace DualityAudit
open Standard.Singular
variable (X : TopCat.{0})

example (n : ℕ) (u : C(simplex (n+1),X)) :
    boundary X n (Finsupp.single u 1) =
      ∑ i : Fin (n+2), (-1:ℚ)^i.val • Finsupp.single (u.comp (Standard.Singular.face i)) (1:ℚ) :=
  boundaryGen u

example : cyclesC X 0 = ⊤ := rfl
example (n : ℕ) : cyclesC X (n+1) = LinearMap.ker (boundary X n) := rfl

example (n : ℕ) : Nonempty (S X n ≃ₗ[ℚ] Module.Dual ℚ (Standard.Singular.Homology X n)) :=
  ⟨duality X n⟩

example :
    ((∀ n, Module.Finite ℚ (S X n)) ∧ ∃ N, ∀ n, N ≤ n → Subsingleton (S X n)) ↔
    ((∀ n, Module.Finite ℚ (Standard.Singular.Homology X n)) ∧
      ∃ N, ∀ n, N ≤ n → Subsingleton (Standard.Singular.Homology X n)) := finiteTotal X

example : chi X = ∑ᶠ n : ℕ, (-1:ℤ)^n * (Module.finrank ℚ (Standard.Singular.Homology X n) : ℤ) :=
  eulerEquality X
#print axioms Standard.Singular.duality
#print axioms Standard.Singular.finiteTotal
#print axioms Standard.Singular.eulerEquality
end DualityAudit

-- An independent consumer at one point, with no k-space hypothesis on the fibre.
open Standard.Singular.Theta in
example (cw : CWApprox) (wi : Singular.Hatcher)
    (iso : Isomorphism chain) (nn : Singular.homEulerLaw)
    (pos : Singular.homPresentation iso) (sv : FreeCubes.fixedVertices)
    (ss : SerreQuotient.source) (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base)
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f))
    (hc : Module.Finite ℚ (DirectSum ℕ (Singular.S (fibre f))))
    (hp : Module.Finite ℚ (DirectSum ℕ (fun i => TensorProduct ℤ ℚ
      (Additive (HomotopyGroup.Pi (i+2) (fibre f) x)))))
    (ne : Singular.chi (fibre f) ≠ 0) :
    ∀ r a b (hr : 2 ≤ r), d (canonical f.p x.val) r a (a+b) hr = 0 :=
  collapsePaper cw wi iso nn pos sv ss f x ke kb se sb sf hc hp ne
#check Standard.collapsePaper
#print axioms Standard.collapsePaper
#print Standard.FreeCubes.fixedVertices
#print Standard.SerreQuotient.source
#print Standard.SerreQuotient.PropositionSix
#print Standard.SerreQuotient.TheoremThree
#print Standard.Coeff.LocalH
#check Standard.Coeff.uniqueClass
#check Standard.Coeff.value
#check Standard.SerreQuotient.toCycles
#print Standard.Coeff.Identification
#check Standard.Coeff.relation
#check Standard.Coeff.unique
#check Standard.Coeff.simpleCup
#check Standard.FreeCubes.equiv
#check Standard.FreeCubes.filtered
#check Standard.FreeCubes.chain
#check Standard.Collar.changeRat
#check Standard.finiteDirect
#check Standard.SerreEight.propositionEight
