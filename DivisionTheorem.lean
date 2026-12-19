import Successive
import Splitting

namespace R6.DivisionTheorem
open MvPolynomial Concrete RingTheory.Sequence Transition
variable {k σ : Type} [Field k] [Fintype σ]
local notation "S" => MvPolynomial σ k

-- An element has signed degree a if it has a homogeneous representative
-- in that degree. In negative degrees only zero is admitted.
def Lowers (w : σ → ℕ) (J : Ideal S) (s : ℤ) (D : Derivation k (S ⧸ J) (S ⧸ J)) : Prop :=
  ∀ (a : ℤ) (x : S ⧸ J), grade w J a x → grade w J (a-s) (D x)

omit [Fintype σ] in
theorem representative {J : Ideal (MvPolynomial σ k)} {w : σ → ℕ} {a : ℤ}
    {x : S ⧸ J} (hx : grade w J a x) :
    ∃ y : S, Bridge.Deg w a y ∧ Ideal.Quotient.mk J y = x := by
  unfold grade at hx
  by_cases ha : a < 0
  · rw [if_pos ha] at hx
    exact ⟨0,by simp [Bridge.Deg,ha],(map_zero _).trans hx.symm⟩
  · simpa only [Bridge.Deg,if_neg ha] using hx

omit [Fintype σ] in
theorem representatives {J : Ideal (MvPolynomial σ k)} {w : σ → ℕ} {s : ℤ}
    {D : Derivation k (S ⧸ J) (S ⧸ J)} (hd : Lowers w J s D) :
    ∃ y : σ → S, (∀ i, Bridge.Deg w ((w i : ℤ)-s) (y i)) ∧
      ∀ i, Ideal.Quotient.mk J (y i) = D (Ideal.Quotient.mk J (X i)) := by
  have src (i : σ) : grade w J (w i) (Ideal.Quotient.mk J (X i)) := by
    simp only [grade, Nat.cast_nonneg,not_false_eq_true,not_lt.mpr (Int.natCast_nonneg (w i)),
      if_false,Int.toNat_natCast]
    exact ⟨_,isWeightedHomogeneous_X k w i,rfl⟩
  have lift := fun i => representative (hd _ _ (src i))
  exact ⟨fun i => Classical.choose (lift i),fun i => (Classical.choose_spec (lift i)).1,
    fun i => (Classical.choose_spec (lift i)).2⟩

-- The only condition on the rows beyond their support and endpoint
-- conditions is the single-power transfer implication.
theorem vanish {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
    {O : List σ} {H : ℕ → Set (MvPolynomial σ k)}
    (p u : ℕ) [Fact p.Prime] [CharP k p]
    (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (reg : IsRegular S (O.map f)) (order : O.Pairwise (fun i j => d i ≤ d j))
    (empty : H 0 = ∅) (last : ∀ i : σ, X i ∈ H O.length)
    (bound : ∀ P i l, O = P ++ i::l → ∀ g ∈ H P.length, ∀ j ∈ g.vars, w j ≤ d i)
    (transfer : ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^u) (f i) (H P.length) (H (P.length+1)))
    (s : ℤ) (hs : 0 < s)
    (D : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : Lowers w (Ideal.span (Set.range f)) s D) : D = 0 := by
  obtain ⟨y,deg,hy⟩ := representatives low
  obtain ⟨sp⟩ := Splitting.frobeniusSplit (σ := σ) (k := k) p u
  exact Successive.vanish hom pos all reg order empty last bound transfer p u rfl sp s hs D y deg hy
end R6.DivisionTheorem
