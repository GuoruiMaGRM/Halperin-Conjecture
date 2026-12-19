import C7All
import C7First
namespace R6.C7
open MvPolynomial RingTheory.Sequence StageChoice LocalPass Transition
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (hd : O.Nodup) (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
local notation "reg0" => (HomogeneousRegular.regular hom wp pos all hd fin)
local notation "nil0" => (Terminal.coordinateNil hom wp all fin)
local notation "pair0" => (chosen hom pos reg0 nil0)
local notation "len0" => (Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))


def socle (w d : σ → ℕ) : ℕ := (∑ i, d i) - ∑ i, w i
def height (O : List σ) (w d : σ → ℕ) (L : ℕ) : ℕ :=
  match O with
  | _::i::_::_ => L * socle w d / (2*d i)
  | _ => 0

def NormalStages := ∀ P i l (e : O = P ++ i::l), l ≠ [] →
  ∀ x ∈ ReducedFibre.closure (pair0 P i l e), ∃ y ∈ (pair0 P i l e).R,
    x = TwoStep.red (pair0 P i l e) y

def Estimate := ∀ P i l (e : O = P ++ i::l), P ≠ [] → l ≠ [] →
  ∃ M, Conductor (pair0 P i l e) M ∧ 2*d i*M ≤ len0 * socle w d

theorem normal (geo : BranchTheorem.Branches hom wp pos all hd fin)
    (norm : NormalStages hom wp pos all hd fin)
    {m r : ℕ} (nil : len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r))
    (G : ℕ → Set S) (gen : Generators O f G) (last : G O.length = Set.range X) :
    ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  refine common hom wp pos all hd fin geo nil ?_ G gen last
  intro P i l e ne
  refine ⟨0,?_,by simp⟩
  intro x hx
  simpa only [pow_zero,one_mul] using norm P i l e ne x hx

theorem bounded (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin)
    (estimate : Estimate hom wp pos all hd fin)
    {m r : ℕ} (le : len0 * height O w d len0 ≤ p^m)
    (nil : len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r))
    (G : ℕ → Set S) (gen : Generators O f G) (last : G O.length = Set.range X) :
    ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  refine common hom wp pos all hd fin geo nil ?_ G gen last
  intro P i l e ne
  cases P with
  | nil => exact ⟨0,start (f i) _,by simp⟩
  | cons x xs =>
    obtain ⟨M,hM,b⟩ := estimate _ _ _ e (by simp) ne
    refine ⟨M,hM,le_trans (Nat.mul_le_mul_left _ ?_) le⟩
    rw [e]
    rw [e] at order
    cases xs with
    | nil =>
      cases l with
      | nil => contradiction
      | cons y ys =>
        exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (pos i))).mpr
          (by rw [mul_comm]; exact b)
    | cons j js =>
      have ji : d j ≤ d i := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 i
        (by simp)
      have ht : height ((x::j::js) ++ i::l) w d len0 = len0 * socle w d / (2*d j) := by cases js <;> rfl
      rw [ht]
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (pos j))).mpr
      rw [mul_comm]
      exact le_trans (Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 ji)) b

theorem short (size : O.length ≤ 2)
    (geo : BranchTheorem.Branches hom wp pos all hd fin)
    {m r : ℕ} (nil : len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r))
    (G : ℕ → Set S) (gen : Generators O f G) (last : G O.length = Set.range X) :
    ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  refine common hom wp pos all hd fin geo nil ?_ G gen last
  intro P i l e ne
  have hl := List.length_pos_iff.mpr ne
  rw [e,List.length_append,List.length_cons] at size
  have q : P = [] := List.length_eq_zero_iff.mp (by omega)
  subst P
  exact ⟨0,start (f i) _,by simp⟩
end
end R6.C7
