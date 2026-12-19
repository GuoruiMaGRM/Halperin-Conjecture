import C7Stage
import C7Nil
namespace R6.C7
open MvPolynomial RingTheory.Sequence StageChoice LocalPass Transition
noncomputable section
theorem back {B T : Type} [CommRing B] [CommRing T] (f : B →+* T) (inj : Function.Injective f)
    {q : ℕ} (kill : Kill T q) : Kill B q := by
  intro x hx
  apply inj
  rw [map_pow,map_zero]
  exact kill _ (hx.map f)

theorem next {B : Type} [CommRing B] {I J : Ideal B} {a : B} {q : ℕ}
    (eq : J = Cancellation.plus I a) (kill : Kill (B ⧸ J) q) :
    Kill ((B ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I a}) q := by
  have inc : I ≤ J := eq.symm ▸ le_sup_left
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rintro ⟨n,hn⟩
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] at hn
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  apply (Cancellation.kernel inc eq _).mp
  rw [map_pow]
  exact kill _ ⟨n,by rw [← map_pow]; exact (Cancellation.kernel inc eq _).mpr hn⟩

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

def NilTest (q : ℕ) := ∀ P i l (e : O = P ++ i::l), Kill (pair0 P i l e).T q
def Budget (q : ℕ) := ∀ P i l (e : O = P ++ i::l), l ≠ [] →
  ∃ M, Conductor (pair0 P i l e) M ∧ len0 * M ≤ q

omit [Fintype σ] in
include all in
theorem idealEq : Ideal.ofList (O.map f) = Ideal.span (Set.range f) := by
  unfold Ideal.ofList
  congr 1
  ext x
  simp [List.mem_map,all,Set.mem_range]

omit [Fintype σ] in
include pos hom in
theorem homogeneous (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l) :
    ∀ x ∈ P.map f ++ f i::l.map f, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d := by
  rw [← List.map_cons,← List.map_append,← e]
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,pos j,hom j⟩

theorem nilTestOfLength {q : ℕ} (le : len0 ≤ q) : NilTest hom wp pos all hd fin q := by
  intro P i l e
  exact nilStage w (l.map f) (homogeneous hom pos P i l e)
    (by rw [← List.map_cons,← List.map_append,← e,idealEq all]) fin _
    (stage hom pos reg0 nil0 P i l e).choose_spec le

set_option maxHeartbeats 800000 in
theorem common (geo : BranchTheorem.Branches hom wp pos all hd fin)
    {m r : ℕ} (nil : len0 ≤ p^r ∨ NilTest hom wp pos all hd fin (p^r))
    (budget : Budget hom wp pos all hd fin (p^m))
    (G : ℕ → Set S) (gen : Generators O f G) (last : G O.length = Set.range X) :
    ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^(m+r)) (f i) (G P.length) (G (P.length+1)) := by
  have kill := nil.elim (nilTestOfLength hom wp pos all hd fin) id
  have vars (i : σ) : X i ∈ G O.length := by rw [last]; exact ⟨i,rfl⟩
  have terminal : ∀ b ∈ G O.length, b ∈ (Ideal.ofList (O.map f)).radical := by
    rw [last]
    rintro _ ⟨i,rfl⟩
    exact nil0 i
  intro P i l e
  have eq : O.map f = P.map f ++ f i :: l.map f := by rw [e,List.map_append,List.map_cons]
  apply stagePass (m₀:=m) w (l.map f) (homogeneous hom pos P i l e)
    (by rw [← eq,idealEq all]) fin (pair0 P i l e)
    (stage hom pos reg0 nil0 P i l e).choose_spec (geo P i l e) _ _ (gen P i l e)
    (proper _ _ (eq ▸ reg0)) (kill P i l e)
  · intro nonempty
    refine ⟨?_,budget P i l e (by rintro rfl; simp at nonempty)⟩
    cases l with
    | nil => simp at nonempty
    | cons j l =>
      have en : O = (P ++ [i]) ++ j::l := by simp [e]
      apply next (J:=Ideal.ofList ((P ++ [i]).map f))
        (by simp only [List.map_append,List.map_singleton,Ideal.ofList_append,
          Ideal.ofList_singleton,Cancellation.plus])
      exact back _ (TwoStep.faithful (pair0 _ _ _ en)) (kill _ _ _ en)
  · exact BranchPass.nextRadical f G (LocalPass.supply (p:=p) hom pos reg0 vars terminal gen geo)
      terminal P i l e
end
end R6.C7
