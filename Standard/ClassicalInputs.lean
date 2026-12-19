import Standard.WeakGroups
noncomputable section
namespace Standard
open R6 R6.RationalProfile R6.SerreSpaces Ordinary MvPolynomial

def WeakCohomology : Prop :=
  ∀ (X Y : TopCat.{0}) (c : C(Y,X)), kSpace X → SimplyConnectedSpace X →
    cellular Y → weak c → ∀ n, Function.Bijective (induced c n)

def PositiveQuotient (h : Associative) : Prop :=
  ∀ X : TopCat.{0}, cellular X → elliptic X → 0 < euler X →
    ∃ (m : ℕ) (w d : Fin m → ℕ) (f : Fin m → MvPolynomial (Fin m) ℚ),
      (∀ i, 0 < w i) ∧ (∀ i, Even (w i)) ∧ (∀ i, 0 < d i) ∧
      (∀ i, IsWeightedHomogeneous w (f i) (d i)) ∧
      ∃ e : (MvPolynomial (Fin m) ℚ ⧸ Ideal.span (Set.range f)) ≃ₐ[ℚ] (total h X).A,
        ∀ (n : ℕ) (u : MvPolynomial (Fin m) ℚ), IsWeightedHomogeneous w u n →
          ∃ z, (total h X).inc n z = e (Ideal.Quotient.mk (Ideal.span (Set.range f)) u)

variable {X : TopCat.{0}} {m : ℕ} {w : Fin m → ℕ} {f : Fin m → MvPolynomial (Fin m) ℚ}
local notation "J" => Ideal.span (Set.range f)
local notation "S" => MvPolynomial (Fin m) ℚ
theorem reflectGrade (A : Total X) (e : (S ⧸ J) ≃ₐ[ℚ] A.A)
    (he : ∀ (n : ℕ) (u : S), IsWeightedHomogeneous w u n →
      ∃ z, A.inc n z = e (Ideal.Quotient.mk J u)) (b : ℤ) (y : S ⧸ J) :
    e y ∈ A.G b ↔ y ∈ HilbertPiece.piece w J b := by
  by_cases hb : b < 0
  · rw [HilbertPiece.negative _ _ hb]
    simp [Total.G,hb]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hb)
  rw [A.natG]
  constructor
  · rintro ⟨v,hv⟩
    have aux (u : S ⧸ J) :
        e.symm (A.inc n (A.pr n (e u))) ∈ HilbertPiece.piece w J n := by
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add]
        exact Submodule.add_mem _ hp hq
      | monomial a c =>
        have hom := isWeightedHomogeneous_monomial w a c rfl
        obtain ⟨z,hz⟩ := he _ _ hom
        rw [← hz]
        by_cases g : n = Finsupp.weight w a
        · subst n
          rw [A.left,hz,AlgEquiv.symm_apply_apply]
          change Concrete.grade w J (↑(Finsupp.weight w a) : ℤ) (Ideal.Quotient.mk J (monomial a c)) 
          rw [Concrete.grade,if_neg (by omega),Int.toNat_natCast]
          exact ⟨_,hom,rfl⟩
        · rw [A.off _ _ g,map_zero,map_zero]
          exact Submodule.zero_mem _
    have t := aux y
    rw [← hv,A.left,hv,AlgEquiv.symm_apply_apply] at t
    exact t
  · intro t
    change Concrete.grade w J (n:ℤ) y at t
    rw [Concrete.grade,if_neg (by omega),Int.toNat_natCast] at t
    obtain ⟨u,hu,rfl⟩ := t
    exact he n u hu

theorem fixedPresentation (h : Associative) (cw : CWApprox) (wi : WeakCohomology)
    (nn : Nonnegative) (pos : PositiveQuotient h)
    (kx : kSpace X) (el : elliptic X) (ne : euler X ≠ 0) :
    ∃ a : X, Nonempty (Presentation (profile (total h X) a)) := by
  obtain ⟨Y,c,cy,wc⟩ := cw X kx el.1
  have b := wi X Y c kx el.1 cy wc
  let A := total h X
  let B := total h Y
  let e := AlgEquiv.ofBijective (A.pullAlg B c) (A.bij B c b)
  let change (y : Y) : Change (profile A (c y)) (profile B y) :=
    ⟨e,A.gradedPull B c b,rationalIso c wc y⟩
  obtain ⟨y⟩ := wc.1.nonempty
  have ey : elliptic Y := ⟨transferSC c wc el.1,
    transferFinite (fun i => LinearEquiv.ofBijective _ (b i)) el.2.1,
    fun z => transferFinite (fun i => (rationalIso c wc z i).symm) (el.2.2 (c z))⟩
  have eq : euler X = euler Y := by
    rw [euler_eq A (c y),euler_eq B y,RationalProfile.euler (change y)]
  obtain ⟨m,w,d,f,wp,ev,dp,hom,g,hg⟩ :=
    pos Y cy ey (lt_of_le_of_ne (nn Y cy ey) (Ne.symm (eq ▸ ne)))
  let P : Presentation (profile B y) :=
    ⟨m,w,d,f,wp,ev,dp,hom,g,reflectGrade B g hg⟩
  exact ⟨c y,⟨descend (change y) P⟩⟩

theorem concreteCollapse (h : Associative) (cw : CWApprox) (wi : WeakCohomology)
    (nn : Nonnegative) (pos : PositiveQuotient h) (ss : Signed.Serre h)
    (g : Fibration) (x : fibre g) (kf : kSpace (fibre g)) (hb : SimplyConnectedSpace g.base)
    (el : elliptic (fibre g)) (ne : euler (fibre g) ≠ 0) : Filtration.Collapse g.p x.val := by
  obtain ⟨a,⟨P⟩⟩ := fixedPresentation h cw wi nn pos kf el ne
  obtain ⟨C⟩ := ss g x hb el.1 el.2.1
  exact fromSecond (Signed.unsigned h g x C a P) el.2.1

theorem concreteHalperin (h : Associative) (cw : CWApprox) (wi : WeakCohomology)
    (nn : Nonnegative) (pos : PositiveQuotient h) (ss : Signed.Serre h) : Conjecture := by
  intro g x ke kb _ _ hb el ne
  exact concreteCollapse h cw wi nn pos ss g x (fibreCompactlyGenerated g ke kb.1) hb el ne
end Standard
