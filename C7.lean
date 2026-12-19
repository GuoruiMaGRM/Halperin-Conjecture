import C7Conductor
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



include p in
theorem estimate : Estimate hom wp pos all hd fin := by
  intro P i l e _ _
  have eq : O.map f = P.map f ++ f i :: l.map f := by rw [e,List.map_append,List.map_cons]
  obtain ⟨I,ft,b,a,B,hb,be,li,sp⟩ := homogeneousBasis _ fin w
  obtain ⟨M,clear,le⟩ := stageEstimate (p:=p) (l.map f) (eq ▸ reg0) (homogeneous hom pos P i l e)
    (pos i) (hom i) (by rw [← eq,idealEq all]) fin (pair0 P i l e)
    (stage hom pos reg0 nil0 P i l e).choose_spec b a hb li sp
  refine ⟨M,clear,?_⟩
  rw [Nat.mul_assoc,Module.finrank_eq_card_basis B,socle,← weights hom wp pos b a hb B be]
  exact Nat.mul_le_mul_left _ le

/-- Proposition C.7, simultaneously for all stages and all columns.
The same argument allows r = 0 when the stated nilpotence test holds. -/
theorem propositionC7 (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin)
    {m r : ℕ} (le : len0 * height O w d len0 ≤ p^m ∨ NormalStages hom wp pos all hd fin)
    (nil : len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r))
    (G : ℕ → Set S) (gen : Generators O f G) (last : G O.length = Set.range X) :
    ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  rcases le with le|norm
  · exact bounded hom wp pos all hd fin order geo (estimate (p:=p) hom wp pos all hd fin)
      le nil G gen last
  · exact normal hom wp pos all hd fin geo norm nil G gen last

/-- The generating family can be chosen before fixing m and r. -/
theorem simultaneous (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin) :
    ∃ G : ℕ → Set S, G 0 = ∅ ∧ G O.length = Set.range X ∧ (∀ j, (G j).Finite) ∧
      Generators O f G ∧ (∀ P i l, O = P ++ i::l → ∀ x ∈ G P.length, ∀ j ∈ x.vars, w j ≤ d i) ∧
      ∀ m r : ℕ, (len0 * height O w d len0 ≤ p^m ∨ NormalStages hom wp pos all hd fin) →
        (len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r)) →
        ∀ P i l, O = P ++ i::l →
          Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  obtain ⟨G,empty,last,finite,gen,bound⟩ := RadicalFamily.family hom all order
  exact ⟨G,empty,last,finite,gen,bound,fun _ _ le nil =>
    propositionC7 hom wp pos all hd fin order geo le nil G gen last⟩
end
end R6.C7
