import LengthFormula
namespace R6.Statements
open MvPolynomial
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {J : Ideal (MvPolynomial σ k)}

/-- The paper's condition on representatives, with all indices natural.
For m < s the target is zero, not the degree-zero component. -/
def Negative (w : σ → ℕ) (J : Ideal S) (s : ℕ)
    (D : Derivation k (S ⧸ J) (S ⧸ J)) : Prop :=
  ∀ (m : ℕ) (g : S), IsWeightedHomogeneous w g m →
    if m < s then D (Ideal.Quotient.mk J g) = 0
    else ∃ h : S, IsWeightedHomogeneous w h (m-s) ∧
      Ideal.Quotient.mk J h = D (Ideal.Quotient.mk J g)

theorem equivalent (s : ℕ) (D : Derivation k (S ⧸ J) (S ⧸ J)) :
    Negative w J s D ↔ DivisionTheorem.Lowers w J s D := by
  constructor
  · intro h a x hx
    by_cases neg : a < 0
    · rw [Concrete.grade,if_pos neg] at hx
      rw [hx,map_zero]
      exact Grading.gradeZero _ _ _
    rw [Concrete.grade,if_neg neg] at hx
    obtain ⟨g,hg,rfl⟩ := hx
    have t := h a.toNat g hg
    unfold Concrete.grade
    split at t
    · rw [if_pos (by omega)]
      exact t
    · rw [if_neg (by omega),show (a-(s:ℤ)).toNat = a.toNat-s by omega]
      exact t
  · intro h m g hg
    have src : Concrete.grade w J (m:ℤ) (Ideal.Quotient.mk J g) := by
      rw [Concrete.grade,if_neg (by omega),Int.toNat_natCast]
      exact ⟨g,hg,rfl⟩
    have t := h _ _ src
    unfold Concrete.grade at t
    split
    · rw [if_pos (by omega)] at t
      exact t
    · rw [if_neg (by omega),show ((m:ℤ)-(s:ℤ)).toNat = m-s by omega] at t
      exact t

variable [Fintype σ] {d : σ → ℕ} {f : σ → MvPolynomial σ k}
local notation "A" => (MvPolynomial σ k ⧸ Ideal.span (Set.range f))
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (wp : ∀ i, 0 < w i)
    (pos : ∀ i, 0 < d i) (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
include hom wp pos fin

theorem mainA [CharZero k] (s : ℕ) (hs : 0 < s) (D : Derivation k A A)
    (neg : Negative w (Ideal.span (Set.range f)) s D) : D = 0 :=
  MainA.vanish hom wp pos fin s (by omega) D ((equivalent s D).mp neg)

theorem mainB {p : ℕ} [CharP k p]
    (lt : (∏ i, (d i : ℚ)) / (∏ i, (w i : ℚ)) < (p : ℚ))
    (s : ℕ) (hs : 0 < s) (D : Derivation k A A)
    (neg : Negative w (Ideal.span (Set.range f)) s D) : D = 0 := by
  rw [← LengthFormula.ratio hom wp pos fin] at lt
  have h : Module.finrank k A < p := by exact_mod_cast lt
  exact MainB.vanish hom wp pos fin h s (by omega) D ((equivalent s D).mp neg)
end R6.Statements
