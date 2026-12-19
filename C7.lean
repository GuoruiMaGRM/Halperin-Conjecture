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
  apply Nat.mul_le_mul_left
  refine (Nat.mul_le_mul_left _ le).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (mul_comm _ _).le.trans (Nat.div_mul_le_self _ _)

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

open FreeStep FreeSpan FreeTower Cancellation Concrete
variable {I : Type} [Fintype I]
local notation "J₀" => (Ideal.span (Set.range f))

/-- The rounded contribution of each column is counted separately. -/
def sharpHeight (O : List σ) (d : σ → ℕ) (a : I → ℕ) : ℕ :=
  match O with
  | _::i::_::_ => ∑ j, a j / d i
  | _ => 0

include hom wp pos in
theorem sharpHeight_le (b : I → S) (a : I → ℕ) (B : Basis I k (S ⧸ J₀))
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (a i))
    (be : ∀ i, Ideal.Quotient.mk J₀ (b i) = B i) :
    sharpHeight O d a ≤ height O w d len0 := by
  match O with
  | _::i::_::_ =>
    change (∑ j, a j / d i) ≤ len0 * socle w d / (2*d i)
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 2) (pos i))).mpr
    rw [Module.finrank_eq_card_basis B,socle,← weights hom wp pos b a hb B be,
      mul_comm, Nat.mul_assoc,Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ =>
      (mul_comm _ _).le.trans (Nat.div_mul_le_self _ _))
  | [] | [_] | [_,_] => exact le_rfl

/-- Proposition C.7 for any homogeneous lifts of a basis and any admissible generators. -/
theorem propositionC7Sharp (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin)
    (b : I → S) (a : I → ℕ) (B : Basis I k (S ⧸ J₀))
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (a i))
    (be : ∀ i, Ideal.Quotient.mk J₀ (b i) = B i)
    {m r : ℕ} (le : len0 * sharpHeight O d a ≤ p^m ∨ NormalStages hom wp pos all hd fin)
    (nil : len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r))
    (G : ℕ → Set S) (gen : Generators O f G) (last : G O.length = Set.range X) :
    ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  rcases le with le|norm
  case inr => exact normal hom wp pos all hd fin geo norm nil G gen last
  classical
  have ev (u : I → k) : Ideal.Quotient.mk J₀ (total C b u) = ∑ i, u i • B i := by
    rw [total,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,be,← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap,Algebra.smul_def]
  have li : Independent J₀ (C : k →+* S) b := fun u hu =>
    Fintype.linearIndependent_iff.mp B.linearIndependent u
      ((ev u).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hu))
  have sp : Spans J₀ (C : k →+* S) b := by
    intro x
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (B.span_eq.ge (show Ideal.Quotient.mk J₀ x ∈ (⊤ : Submodule k (S ⧸ J₀)) from trivial))
    exact ⟨u,Ideal.Quotient.eq.mp (hu.symm.trans (ev u).symm)⟩
  refine common hom wp pos all hd fin geo nil ?_ G gen last
  intro P i l e ne
  cases P with
  | nil => exact ⟨0,start (f i) _,by simp⟩
  | cons x xs =>
    have eq : O.map f = (x::xs).map f ++ f i :: l.map f := by simp only [e,List.map_append,List.map_cons]
    obtain ⟨M,hM,h⟩ := stageEstimate (p:=p) (l.map f) (eq ▸ reg0)
      (homogeneous hom pos _ i l e) (pos i) (hom i) (by rw [← eq,idealEq all]) fin
      (pair0 _ i l e) (stage hom pos reg0 nil0 _ i l e).choose_spec b a hb li sp
    refine ⟨M,hM,le_trans (Nat.mul_le_mul_left _ ?_) le⟩
    rw [e] at order ⊢
    cases xs with
    | nil => cases l with
      | nil => contradiction
      | cons y ys => exact h
    | cons j js =>
      have ji : d j ≤ d i := (List.pairwise_cons.mp (List.pairwise_cons.mp order).2).1 i
        (by simp)
      have ht : sharpHeight ((x::j::js) ++ i::l) d a = ∑ t, a t / d j := by cases js <;> rfl
      rw [ht]
      exact h.trans (Finset.sum_le_sum fun t _ => (Nat.le_div_iff_mul_le (pos j)).mpr
        ((Nat.mul_le_mul_left _ ji).trans (Nat.div_mul_le_self _ _)))

theorem simultaneousSharp (order : O.Pairwise (fun i j => d i ≤ d j))
    (geo : BranchTheorem.Branches hom wp pos all hd fin) :
    ∃ (I : Type) (_ : Fintype I) (b : I → S) (a : I → ℕ) (B : Basis I k (S ⧸ J₀)),
      (∀ i, IsWeightedHomogeneous w (b i) (a i)) ∧ (∀ i, Ideal.Quotient.mk J₀ (b i) = B i) ∧
      sharpHeight O d a ≤ height O w d len0 ∧
      ∃ G : ℕ → Set S, G 0 = ∅ ∧ G O.length = Set.range X ∧ (∀ j, (G j).Finite) ∧
        Generators O f G ∧ (∀ P i l, O = P ++ i::l → ∀ x ∈ G P.length, ∀ j ∈ x.vars, w j ≤ d i) ∧
        ∀ m r : ℕ, (len0 * sharpHeight O d a ≤ p^m ∨ NormalStages hom wp pos all hd fin) →
          (len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r)) →
          ∀ P i l, O = P ++ i::l →
            Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  obtain ⟨I,ft,b,a,B,hb,be,_,_⟩ := homogeneousBasis _ fin w
  obtain ⟨G,empty,last,finite,gen,bound⟩ := RadicalFamily.family hom all order
  exact ⟨I,ft,b,a,B,hb,be,sharpHeight_le (O:=O) hom wp pos b a B hb be,
    G,empty,last,finite,gen,bound,fun _ _ le nil =>
    propositionC7Sharp hom wp pos all hd fin order geo b a B hb be le nil G gen last⟩
end
end R6.C7
