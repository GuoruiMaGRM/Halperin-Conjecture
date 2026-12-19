import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace R6.Weighted
open MvPolynomial
variable {k σ : Type} [CommRing k]
local notation "S" => MvPolynomial σ k
variable (w : σ → ℕ)

-- Project all multiples into a prescribed ideal J.
def testIdeal (J : Ideal S) (a : ℕ) : Ideal S where
  carrier := {x | ∀ r : S, weightedHomogeneousComponent w a (r*x) ∈ J}
  zero_mem' := by intro r; simp
  add_mem' := by
    intro x y hx hy r
    rw [mul_add, map_add]
    exact J.add_mem (hx r) (hy r)
  smul_mem' := by
    intro c x hx r
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

theorem generator (J : Ideal S) (a b : ℕ) (x : S)
    (hx : IsWeightedHomogeneous w x b) (ok : x ∈ J ∨ a < b) :
    x ∈ testIdeal w J a := by
  intro r
  induction r using MvPolynomial.induction_on' with
  | monomial e c =>
    have h := (isWeightedHomogeneous_monomial w e c rfl).mul hx
    by_cases he : a = Finsupp.weight w e + b
    · rw [he, h.weightedHomogeneousComponent_same]
      exact J.mul_mem_left _ (ok.resolve_right (by omega))
    · rw [h.weightedHomogeneousComponent_ne _ he]
      exact J.zero_mem
  | add p r hp hr =>
    rw [add_mul, map_add]
    exact J.add_mem hp hr

def trunc (J : Ideal S) (U : Set S) (q : ℕ) : Ideal S :=
  J ⊔ Ideal.span ((fun x : S => x^q) '' U)

variable {w : σ → ℕ} {G U : Set (MvPolynomial σ k)} {d q : ℕ}

theorem project_mem
    (old : ∀ x : MvPolynomial σ k, x ∈ G → ∃ b, IsWeightedHomogeneous w x b)
    (next : ∀ x : MvPolynomial σ k, x ∈ U → ∃ b, d ≤ b ∧ IsWeightedHomogeneous w x b)
    {a : ℕ} (lt : a < q*d) {x : S} (hx : x ∈ trunc (Ideal.span G) U q) :
    weightedHomogeneousComponent w a x ∈ Ideal.span G := by
  have le : trunc (Ideal.span G) U q ≤ testIdeal w (Ideal.span G) a := by
    apply sup_le
    · apply Ideal.span_le.mpr
      intro g hg
      obtain ⟨b,hb⟩ := old g hg
      exact generator w _ _ b _ hb (.inl (Ideal.subset_span hg))
    · apply Ideal.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      obtain ⟨b,db,hb⟩ := next g hg
      exact generator w _ _ _ _ (hb.pow q)
        (.inr (by simpa only [smul_eq_mul] using lt.trans_le (Nat.mul_le_mul_left q db)))
  have h : ∀ r : S, weightedHomogeneousComponent w a (r*x) ∈ Ideal.span G := le hx
  simpa only [one_mul] using h 1

theorem low
    (old : ∀ x : MvPolynomial σ k, x ∈ G → ∃ b, IsWeightedHomogeneous w x b)
    (next : ∀ x : MvPolynomial σ k, x ∈ U → ∃ b, d ≤ b ∧ IsWeightedHomogeneous w x b)
    {a : ℕ} (lt : a < q*d) {x y : S}
    (gx : IsWeightedHomogeneous w x a) (gy : IsWeightedHomogeneous w y a)
    (same : Ideal.Quotient.mk (trunc (Ideal.span G) U q) x =
      Ideal.Quotient.mk (trunc (Ideal.span G) U q) y) :
    Ideal.Quotient.mk (Ideal.span G) x = Ideal.Quotient.mk (Ideal.span G) y := by
  apply Ideal.Quotient.eq.mpr
  have e := project_mem old next lt (Ideal.Quotient.eq.mp same)
  rwa [map_sub, gx.weightedHomogeneousComponent_same, gy.weightedHomogeneousComponent_same] at e
end R6.Weighted
