import Weighted
import Tower

noncomputable section
namespace R6.Concrete
open MvPolynomial Weighted Tower
variable {k σ : Type} [CommRing k]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {G U : Set (MvPolynomial σ k)} {q d : ℕ}

def Stable (w : σ → ℕ) (J : Ideal S) : Prop :=
  ∀ a : ℕ, ∀ x ∈ J, weightedHomogeneousComponent w a x ∈ J

theorem stableTrunc (old : ∀ x ∈ G, ∃ b, IsWeightedHomogeneous w x b)
    (next : ∀ x ∈ U, ∃ b, d ≤ b ∧ IsWeightedHomogeneous w x b) :
    Stable w (trunc (Ideal.span G) U q) := by
  let L := trunc (Ideal.span G) U q
  intro a x hx
  have le : L ≤ testIdeal w L a := by
    apply sup_le
    · apply Ideal.span_le.mpr
      intro g hg
      obtain ⟨b,hb⟩ := old g hg
      exact generator w L _ b _ hb (.inl ((show Ideal.span G ≤ L from le_sup_left) (Ideal.subset_span hg)))
    · apply Ideal.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      obtain ⟨b,_,hb⟩ := next g hg
      apply generator w L _ _ _ (hb.pow q)
      exact .inl ((show Ideal.span ((fun x : S => x^q) '' U) ≤ L from le_sup_right) (Ideal.subset_span ⟨g,hg,rfl⟩))
  have h : ∀ r : S, weightedHomogeneousComponent w a (r*x) ∈ L := le hx
  simpa only [one_mul] using h 1

def rep (J : Ideal S) (v : S ⧸ J) : S :=
  Classical.choose (Ideal.Quotient.mk_surjective v)

def proj (w : σ → ℕ) (J : Ideal S) (a : ℤ) (v : S ⧸ J) : S ⧸ J :=
  if a < 0 then 0 else
    Ideal.Quotient.mk J (weightedHomogeneousComponent w a.toNat (rep J v))

def grade (w : σ → ℕ) (J : Ideal S) (a : ℤ) (v : S ⧸ J) : Prop :=
  if a < 0 then v = 0 else
    ∃ x : S, IsWeightedHomogeneous w x a.toNat ∧ Ideal.Quotient.mk J x = v

theorem projMk {J : Ideal S} (st : Stable w J) (a : ℤ) (ha : 0 ≤ a) (x : S) :
    proj w J a (Ideal.Quotient.mk J x) =
      Ideal.Quotient.mk J (weightedHomogeneousComponent w a.toNat x) := by
  rw [proj, if_neg (not_lt.mpr ha)]
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  apply st
  apply Ideal.Quotient.eq.mp
  exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk J x))

theorem idem {J : Ideal S} (st : Stable w J) (a : ℤ) (x : S ⧸ J) :
    proj w J a (proj w J a x) = proj w J a x := by
  by_cases ha : a < 0
  · simp [proj, ha]
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [projMk st a (le_of_not_gt ha), projMk st a (le_of_not_gt ha),
    (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) a.toNat y).weightedHomogeneousComponent_same]

theorem lift {J L : Ideal S} (inc : J ≤ L) (st : Stable w L)
    (a : ℤ) (x : S ⧸ L) (fix : proj w L a x = x) :
    ∃ y, grade w J a y ∧ Ideal.Quotient.factor inc y = x := by
  by_cases ha : a < 0
  · simp only [proj, if_pos ha] at fix
    exact ⟨0,by simp [grade,ha], (map_zero _).trans fix⟩
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [projMk st a (le_of_not_gt ha)] at fix
  refine ⟨Ideal.Quotient.mk J (weightedHomogeneousComponent w a.toNat z), ?_, ?_⟩
  · rw [grade, if_neg ha]
    exact ⟨_,weightedHomogeneousComponent_isWeightedHomogeneous _ _,rfl⟩
  · rw [Ideal.Quotient.factor_mk]
    exact fix

variable [Fintype σ]
def pairing (J : Ideal S) (q : ℕ) (f : S) (u : σ → S ⧸ J) : S ⧸ J :=
  ∑ i, (Ideal.Quotient.mk J (pderiv i f))^q * u i

def stage (w : σ → ℕ) (G U : Set S) (q d : ℕ)
    (old : ∀ x ∈ G, ∃ b, IsWeightedHomogeneous w x b)
    (next : ∀ x ∈ U, ∃ b, d ≤ b ∧ IsWeightedHomogeneous w x b)
    (f : σ → S) (H : Set S) : Stage σ where
  B := S ⧸ Ideal.span G
  C := S ⧸ trunc (Ideal.span G) U q
  φ := Ideal.Quotient.factor (show Ideal.span G ≤ trunc (Ideal.span G) U q from le_sup_left)
  φzero := map_zero _
  grade := grade w _
  proj := proj w _
  idem := idem (stableTrunc old next)
  lift := lift _ (stableTrunc old next)
  eqn i := pairing _ q (f i)
  G := H
  row g := pairing _ q g.val

theorem stageLow (old : ∀ x ∈ G, ∃ b, IsWeightedHomogeneous w x b)
    (next : ∀ x ∈ U, ∃ b, d ≤ b ∧ IsWeightedHomogeneous w x b)
    (f : σ → S) (H : Set S) (a : ℤ) (lt : a < (q : ℤ)*d) :
    let D := stage w G U q d old next f H
    ∀ x y, D.grade a x → D.grade a y → D.φ x = D.φ y → x = y := by
  intro D x y hx hy eq
  change grade w (Ideal.span G) a x at hx
  change grade w (Ideal.span G) a y at hy
  by_cases ha : a < 0
  · simp only [grade, if_pos ha] at hx hy
    exact hx.trans hy.symm
  rw [grade,if_neg ha] at hx hy
  obtain ⟨r,hr,rfl⟩ := hx
  obtain ⟨s,hs,rfl⟩ := hy
  have bound : a.toNat < q*d := by
    rw [← Nat.cast_mul] at lt
    omega
  exact Weighted.low old next bound hr hs eq

theorem variableRow (J : Ideal S) (hq : 0 < q) (i : σ) (u : σ → S ⧸ J) :
    pairing J q (X i) u = u i := by
  classical
  unfold pairing
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [pderiv_X_of_ne ne.symm, zero_pow hq.ne']
  · simp

end R6.Concrete
