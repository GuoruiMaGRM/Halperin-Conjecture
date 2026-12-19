import RadicalFamily
import Terminal
namespace R6.Positive
open MvPolynomial RingTheory.Sequence StageChoice LocalPass Transition
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (reg : IsRegular (MvPolynomial σ k) (O.map f)) (order : O.Pairwise (fun i j => d i ≤ d j))
    (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))

def Branches : Prop :=
  ∀ (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l),
    Criterion (l.map f) (chosen hom pos reg (Terminal.coordinateNil hom wp all fin) P i l e)
      (stage hom pos reg (Terminal.coordinateNil hom wp all fin) P i l e).choose_spec

variable (geo : Branches hom wp pos all reg fin)

include p order geo in
theorem transfer :
    ∃ (G : ℕ → Set S) (u : ℕ), 0 < u ∧ G 0 = ∅ ∧ G O.length = Set.range X ∧
      (∀ j, (G j).Finite) ∧ Generators O f G ∧
      (∀ P i l, O = P ++ i::l → ∀ x ∈ G P.length, ∀ j ∈ x.vars, w j ≤ d i) ∧
      ∀ P i l, O = P ++ i::l →
        Pass (P.map f) (p^u) (f i) (G P.length) (G (P.length+1)) := by
  obtain ⟨G,empty,last,finite,gen,bound⟩ := RadicalFamily.family hom all order
  have vars (i : σ) : X i ∈ G O.length := by rw [last]; exact ⟨i,rfl⟩
  have terminal : ∀ b ∈ G O.length, b ∈ (Ideal.ofList (O.map f)).radical := by
    rw [last]
    rintro _ ⟨i,rfl⟩
    exact Terminal.coordinateNil hom wp all fin i
  obtain ⟨u,hu,tr⟩ := LocalPass.common (p:=p) hom pos reg vars terminal gen geo finite
  exact ⟨G,u,hu,empty,last,finite,gen,bound,tr⟩

include p order geo in
theorem vanish (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 := by
  obtain ⟨G,u,_,empty,last,_,_,bound,tr⟩ :=
    transfer (p:=p) hom wp pos all reg order fin geo
  have vars (i : σ) : X i ∈ G O.length := by rw [last]; exact ⟨i,rfl⟩
  exact DivisionTheorem.vanish p u hom pos all reg order empty vars bound tr s hs δ low
end
end R6.Positive
