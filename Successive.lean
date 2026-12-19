import Transition
import Bridge
noncomputable section
namespace R6.Successive
open RingTheory.Sequence Tower Concrete Transition Ideals MvPolynomial Bridge
variable {k σ : Type} [CommRing k] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {f : σ → MvPolynomial σ k} {w d : σ → ℕ} {q : ℕ}
variable {O : List σ} {H : ℕ → Set (MvPolynomial σ k)}

omit [Fintype σ] in
theorem prev (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (P : List σ) :
    Old w (P.map f) := by
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,hom j⟩

omit [Fintype σ] in
theorem future (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (l : List σ)
    (b : ℕ) (bound : ∀ i ∈ l, b ≤ d i) : Later w b (l.map f) := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,bound j hj,hom j⟩

def level (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (q : ℕ)
    (P l : List σ) (H : ℕ → Set S) : Stage σ :=
  stage w (entries (P.map f)) (entries (l.map f)) q 0 (prev hom P)
    (future hom l 0 (fun _ _ => Nat.zero_le _)) f (H P.length)

theorem noGood (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (hq : 0 < q)
    (reg : IsRegular S (O.map f))
    (order : O.Pairwise (fun i j => d i ≤ d j))
    (bound : ∀ P i l, O = P ++ i::l → ∀ g ∈ H P.length, ∀ j ∈ g.vars, w j ≤ d i)
    (last : ∀ i : σ, X i ∈ H O.length)
    (transfer : ∀ P i l, O = P ++ i::l →
      Pass (P.map f) q (f i) (H P.length) (H (P.length+1)))
    (P l : List σ) (split : O = P ++ l) :
    ¬ Good (level hom q P l H) (fun i => (w i : ℤ)) q := by
  induction l generalizing P with
  | nil =>
    rw [List.append_nil] at split
    apply terminal
    intro i
    have hi : X i ∈ H P.length := by rw [← split]; exact last i
    exact ⟨⟨X i,hi⟩,fun u => variableRow (Ideal.ofList (P.map f)) hq i u⟩
  | cons i l ih =>
    intro good
    have rg : IsRegular S (P.map f ++ f i :: l.map f) := by
      rw [split,List.map_append,List.map_cons] at reg
      exact reg
    have ord := order
    rw [split,List.pairwise_append,List.pairwise_cons] at ord
    have later : Later w (d i) (f i :: l.map f) := by
      apply future hom (i::l)
      intro j hj
      rcases List.mem_cons.mp hj with rfl | h
      · exact le_rfl
      · exact ord.2.1.1 j h
    have old' : Old w (P.map f ++ [f i]) := by
      simpa only [List.map_append,List.map_cons,List.map_nil] using prev hom (P ++ [i])
    have g := advanceActual (P.map f) (l.map f) f i (H P.length) (H (P.length+1))
      (d i) 0 (prev hom P) later old' (future hom l 0 (fun _ _ => Nat.zero_le _))
      (hom i) (pos i) hq rg (bound P i l split) (transfer P i l split) good
    apply ih (P ++ [i]) (by simpa only [List.append_assoc,List.singleton_append] using split)
    unfold level
    simp only [List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_singleton]
    exact g

theorem firstEq (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (all : ∀ i, i ∈ O) (empty : H 0 = ∅) :
    level hom q [] O H = startStage w f q (fun i => ⟨_,hom i⟩) := by
  have eq : entries (O.map f) = Set.range f := by
    ext x
    simp [entries,all]
  unfold level startStage
  simp only [List.map_nil,List.length_nil,eq,empty,show entries ([] : List S) = ∅ by
    ext; simp [entries]]

theorem vanish (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (reg : IsRegular S (O.map f)) (order : O.Pairwise (fun i j => d i ≤ d j))
    (empty : H 0 = ∅) (last : ∀ i : σ, X i ∈ H O.length)
    (bound : ∀ P i l, O = P ++ i::l → ∀ g ∈ H P.length, ∀ j ∈ g.vars, w j ≤ d i)
    (transfer : ∀ P i l, O = P ++ i::l →
      Pass (P.map f) q (f i) (H P.length) (H (P.length+1)))
    (p u : ℕ) [Fact p.Prime] [CharP S p] (eq : q = p^u)
    (split : Start.Split S (iterateFrobenius S p u))
    (s : ℤ) (hs : 0 < s)
    (D : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (y : σ → S) (deg : ∀ i, Deg w ((w i : ℤ)-s) (y i))
    (hy : ∀ i, Ideal.Quotient.mk (Ideal.span (Set.range f)) (y i) =
      D (Ideal.Quotient.mk (Ideal.span (Set.range f)) (X i))) : D = 0 := by
  have hq : 0 < q := eq.symm ▸ pow_pos (Fact.out : p.Prime).pos u
  by_contra nz
  apply noGood hom pos hq reg order bound last transfer [] O rfl
  rw [firstEq hom all empty]
  exact initial _ _ (fun x => by rw [eq,iterateFrobenius_def]) split hq s hs D nz y deg hy
end R6.Successive
