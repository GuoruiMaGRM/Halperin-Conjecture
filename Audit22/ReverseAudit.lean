import HalperinConditional
namespace ReverseAudit
open R6 R6.RationalProfile R6.SerreSpaces R6.SerreInputs R6.MeierCollapse TensorProduct
noncomputable section

/-- FHT §0, Hausdorff compactly generated topology. -/
def FHTSpace (X : TopCat.{0}) : Prop :=
  T2Space X ∧ ∀ s : Set X, (∀ K : Set X, IsCompact K → IsClosed (s ∩ K)) → IsClosed s

variable (T : Theory) (f : Fibration)
abbrev X := fibre f

def CWHere : Prop :=
  ∃ (Y : TopCat.{0}) (c : C(Y,X f)), T.CW Y ∧ T.weak c
def WeakHere : Prop :=
  ∀ (Y : TopCat.{0}) (c : C(Y,X f)), T.CW Y → T.weak c → SimplyConnectedSpace (X f) →
    SimplyConnectedSpace Y ∧ ∃ d : Change (T.Q (X f)) (T.Q Y), ∀ x, d.cohom x = T.pull c x

theorem localPresentation (cw : CWHere T f) (wi : WeakHere T f)
    (nn : EulerNonnegative T) (ps : PositiveStructure T)
    (el : Elliptic T (X f)) (hn : chi (T.Q (X f)) ≠ 0) :
    Nonempty (Presentation (T.Q (X f))) := by
  obtain ⟨Y,c,hY,w⟩ := cw
  obtain ⟨sc,d,_⟩ := wi Y c hY w el.1
  have ey : Elliptic T Y := ⟨sc,finite d el.2⟩
  have hy : chi (T.Q Y) ≠ 0 := (euler d) ▸ hn
  obtain ⟨p⟩ := ps Y hY ey (lt_of_le_of_ne (nn Y hY ey) (Ne.symm hy))
  exact ⟨descend d p⟩

variable (U : Series T f)
def OneChart : Prop :=
  Elliptic T (X f) → Orientable U → Nonempty (Presentation (T.Q (X f))) →
    ∃ p : Presentation (T.Q (X f)), Nonempty (TensorChart U p)

def OneEdgeChart : Prop :=
  Elliptic T (X f) → Orientable U → Nonempty (Presentation (T.Q (X f))) →
    ∃ (p : Presentation (T.Q (X f))) (C : TensorChart U p),
    letI := commRing p
    ∀ x : (T.Q (X f)).H, Permanent U.step (C.e (1 ⊗ₜ[ℚ] x)) →
      x ∈ Set.range (T.pull (inclusion f))

theorem paper (cw : FHTSpace (X f) → CWHere T f)
    (wi : FHTSpace (X f) → WeakHere T f) (nn : EulerNonnegative T)
    (ps : PositiveStructure T) (second : OneChart T f U)
    (_e : FHTSpace f.total) (_b : FHTSpace f.base) (xf : FHTSpace (X f))
    (_he : SimplyConnectedSpace f.total) (hb : SimplyConnectedSpace f.base)
    (hx : SimplyConnectedSpace (X f)) (fin : FiniteType (T.Q (X f)))
    (hn : chi (T.Q (X f)) ≠ 0) :
    ∀ n (z : (U.P n).E), (U.P n).d z = 0 := by
  have el : Elliptic T (X f) := ⟨hx,fin⟩
  obtain ⟨p,⟨C⟩⟩ := second el (trivialAction U hb)
    (localPresentation T f (cw xf) (wi xf) nn ps el hn)
  intro n z
  rw [vanish U el p C n]
  rfl

theorem edge (cw : CWHere T f) (wi : WeakHere T f) (nn : EulerNonnegative T)
    (ps : PositiveStructure T) (comp : OneEdgeChart T f U) (o : Orientable U)
    (el : Elliptic T (X f)) (hn : chi (T.Q (X f)) ≠ 0) :
    Function.Surjective (T.pull (inclusion f)) := by
  obtain ⟨p,C,h⟩ := comp el o (localPresentation T f cw wi nn ps el hn)
  exact fun x => h x (survive U el p C _)

/-- Abstract form of the more general lemma, independent of ellipticity. -/
theorem evenLemma {A B H : Type} [CommRing A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    {G : ℤ → Submodule ℚ A} {P : (n : ℕ) → SerrePage.Page ℚ n}
    (step : ∀ n, SerrePage.Passage (P n) (P (n+1)))
    (chart : MeierDifferential.Chart B G (P 0)) (unit : (1:A) ∈ G 0)
    (neg : ∀ b, b < 0 → G b = ⊥) (rigid : MeierDifferential.Rigid G)
    (i : H → A) (he : MeierCollapse.EdgeImage step chart i) :
    (∀ n, (P n).d = 0) ∧ Function.Surjective i :=
  ⟨MeierCollapse.collapse step chart unit neg rigid,
   MeierCollapse.onto step chart unit neg rigid i he⟩

/-- A profile need not even have a degree-zero unit. -/
def badProfile : Profile where
  H := ℚ
  G := fun _ => ⊥
  pi := fun _ => Fin 0 → ℚ

theorem missingUnit : FiniteType badProfile ∧ (1 : badProfile.H) ∉ badProfile.G 0 := by
  refine ⟨⟨?_,?_,0,?_⟩,?_⟩
  · change Module.Finite ℚ ℚ
    infer_instance
  · intro i
    change Module.Finite ℚ (Fin 0 → ℚ)
    infer_instance
  · intro i _
    change Subsingleton (Fin 0 → ℚ)
    infer_instance
  · change (1 : ℚ) ∉ (⊥ : Submodule ℚ ℚ)
    simp

end
end ReverseAudit
#print axioms ReverseAudit.paper
#print axioms ReverseAudit.edge
#print axioms ReverseAudit.evenLemma
#print axioms ReverseAudit.missingUnit

namespace ReverseAudit
open R6 R6.RationalProfile R6.SerreSpaces R6.SerreInputs R6.SerrePage
noncomputable section

def fake : Theory where
  Q _ := badProfile
  pull _ := LinearMap.id
  CW _ := True
  weak {Y X} _ := SimplyConnectedSpace X → SimplyConnectedSpace Y

theorem fakeEuler (Y : TopCat.{0}) : chi (fake.Q Y) = 0 := by
  change (∑ᶠ i : ℕ, (-1 : ℤ)^i * (Module.finrank ℚ (⊥ : Submodule ℚ ℚ) : ℤ)) = 0
  simp

theorem fakeCW : CWApproximation fake :=
  fun Y => ⟨Y,ContinuousMap.id Y,trivial,fun h => h⟩

theorem fakeWeak : WeakInvariance fake := by
  intro Y Z c h sc
  exact ⟨h sc,⟨AlgEquiv.refl,fun _ _ => Iff.rfl,fun _ => LinearEquiv.refl _ _⟩,fun _ => rfl⟩

theorem fakeNN : EulerNonnegative fake := fun Y _ _ => (fakeEuler Y).ge

theorem fakePS : PositiveStructure fake := by
  intro Y _ _ h
  exact False.elim ((fakeEuler Y).not_gt h)

def fakePage (n : ℕ) : Page ℚ n where
  E := ℚ
  V _ := ⊥
  d := 0
  sign := id
  sign_one := rfl
  square _ := rfl
  rule := by intros; simp
  shift := by intros; simp

def fakeSeries (f : Fibration) : Series fake f where
  P := fakePage
  step n := by
    let e := allCycles (P := fakePage n) rfl
    refine { cls := (cycles (fakePage n)).val, onto := ?_, kernel := ?_, graded := ?_,
             parity := fun _ _ => rfl }
    · intro x
      exact ⟨e x,rfl⟩
    · intro z
      change (z.val : ℚ) = 0 ↔ ∃ _ : ℚ, (0:ℚ) = z.val
      simp [eq_comm]
    · intro b y
      exact ⟨fun h => ⟨e y,h,rfl⟩,by rintro ⟨z,h,rfl⟩; exact h⟩
  monodromy _ := id
  identity _ := rfl

theorem noPresentation (Y : TopCat.{0}) (p : Presentation (fake.Q Y)) : False := by
  letI := commRing p
  have hg : (1 : (fake.Q Y).H) ∈ (fake.Q Y).G 0 := EvenFibre.one p.e p.graded
  exact missingUnit.2 hg

def fakeSecond : SecondPage fake fakeSeries :=
  fun f _ _ p => False.elim (noPresentation (fibre f) p)

theorem fakeEdge : SerreInputs.EdgeImage fake fakeSeries fakeSecond :=
  fun f _ _ p => False.elim (noPresentation (fibre f) p)

theorem vacuity : HalperinConditional.Conjecture fake fakeSeries ∧
    (∀ Y, chi (fake.Q Y) = 0) ∧ (∀ Y, (1 : (fake.Q Y).H) ∉ (fake.Q Y).G 0) :=
  ⟨HalperinConditional.halperin fake fakeCW fakeWeak fakeNN fakePS fakeSeries fakeSecond,
   fakeEuler,fun _ => missingUnit.2⟩

end
end ReverseAudit
#print axioms ReverseAudit.vacuity
#print axioms ReverseAudit.fakeEdge
