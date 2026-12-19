import C7Row
namespace R6.C7
open TwoStep ReducedFibre Canonical Branch BranchPass MvPolynomial Transition
noncomputable section
variable {k σ : Type} [Field k] {p : ℕ} [CharP k p] [Fact p.Prime] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
local notation "Q" => (MvPolynomial σ k ⧸ Ideal.ofList P)

def Conductor {B : Type} [CommRing B] {h : B} (D : Pair B h) (M : ℕ) :=
  ∀ x ∈ closure D, ∃ y ∈ D.R, red D (incl D h)^M * x = red D y

set_option maxHeartbeats 1200000 in
theorem stagePass (w : σ → ℕ) (l : List S) {J : Ideal S}
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (eqJ : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (S ⧸ J))
    (D : Pair Q (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) (geo : LocalPass.Criterion l D tail)
    (H K' : Set S) (gen : Ideal.span H = (Ideal.ofList P).radical)
    (proper : Ideal.ofList P ≠ ⊤) {m₀ r : ℕ} (kill : Kill D.T (p^r))
    (more : 0 < l.length → Kill (Q ⧸ Ideal.span {Ideal.Quotient.mk _ a}) (p^r) ∧
      ∃ M, Conductor D M ∧ Module.finrank k (S ⧸ J)*M ≤ p^m₀)
    (rad : ∀ b ∈ K', b ∈ (Cancellation.plus (Ideal.ofList P) a).radical) :
    Pass P (p^(m₀+r)) a H K' := by
  let n := l.length
  let g := l.get
  have ok := LocalPass.conditions l D tail geo
  letI : Nontrivial Q := Ideal.Quotient.nontrivial proper
  letI : CharP Q p := charP_of_injective_ringHom (algebraMap k Q).injective p
  letI := ok.1
  letI := algE D k
  let A := package D (closure D)
  have ram := fun M => (ok.2 M).1
  choose π v m eq uv tame power using ram
  let L : MaximalSpectrum (closure D) → Place k D.E σ (Conormal.image (Stage.model A)) a g :=
    fun M =>
    { V := V D M
      K := K D M
      ringV := inferInstanceAs (CommRing (V D M))
      loc := inferInstanceAs (IsLocalRing (V D M))
      dom := Canonical.domain D M
      fieldK := inferInstanceAs (Field (K D M))
      ext := inferInstanceAs (Algebra (V D M) (K D M))
      alg := algV D M k
      ess := essentiallyFinite D M k
      W := nonZeroDivisors (V D M)
      localize := inferInstanceAs (IsFractionRing (V D M) (K D M))
      ρ := projection D M
      eval := (intoV D M).comp (Ideal.Quotient.mk (Ideal.ofList P))
      agree := fun x => agree D M (Ideal.Quotient.mk _ x)
      base := fun r => agree D M (algebraMap k Q r)
      π := π M
      nonzero := fun z => nonzero D M (by rw [power M,z,zero_pow (Nat.succ_ne_zero _),zero_mul])
      v := v M
      unit := uv M
      m := m M
      tameIndex := tame M
      ram := power M
      maximal := eq M
      residueInj := (ok.2 M).2.choose
      sep := (ok.2 M).2.choose_spec }
  letI := characteristic D p
  let atlas : Atlas (Stage.model A) g :=
    { branch := L
      algN := fun M => inferInstanceAs (Algebra (closure D) (V D M))
      atPrime := fun (M : MaximalSpectrum (closure D)) => inferInstanceAs (IsLocalization.AtPrime (V D M) M.asIdeal)
      compat := fun M x => restrict D M x
      sub := A.sub
      inv := Stage.unit A }
  refine C7.pass A p gen (fun _ => rfl) atlas (Module.finrank k (S ⧸ J)) ?_ kill more rad
  intro M
  change m M + 1 ≤ _
  rw [← Valuation.index_eq D M (π M) (v M) _ (eq M) (uv M) (power M)]
  letI := algV D M k
  have bd := BranchLength.product w l hom eqJ fin D tail M
  unfold ResidueDegree.DegreeBound at bd
  letI := (IsFractionRing.lift (K:=FractionRing (MvPolynomial (Fin l.length) k))
    (LocalPass.residueIndependent l D tail M)).toAlgebra
  letI := bd.1
  exact (Nat.le_mul_of_pos_right _ (Module.finrank_pos (R:=FractionRing (MvPolynomial (Fin l.length) k))
    (M:=IsLocalRing.ResidueField (V D M)))).trans bd.2
end
end R6.C7
