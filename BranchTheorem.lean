import HomogeneousRegular
import Positive
namespace R6.BranchTheorem
open MvPolynomial Transition
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (hd : O.Nodup) (order : O.Pairwise (fun i j => d i ≤ d j))
    (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))

def Branches : Prop :=
  Positive.Branches hom wp pos all (HomogeneousRegular.regular hom wp pos all hd fin) fin

variable (geo : Branches hom wp pos all hd fin)

include p order geo in
theorem transfer :
    ∃ (G : ℕ → Set S) (u : ℕ), 0 < u ∧ G 0 = ∅ ∧ G O.length = Set.range X ∧
      (∀ j, (G j).Finite) ∧ LocalPass.Generators O f G ∧
      (∀ P i l, O = P ++ i::l → ∀ x ∈ G P.length, ∀ j ∈ x.vars, w j ≤ d i) ∧
      ∀ P i l, O = P ++ i::l →
        Pass (P.map f) (p^u) (f i) (G P.length) (G (P.length+1)) :=
  Positive.transfer hom wp pos all (HomogeneousRegular.regular hom wp pos all hd fin) order fin geo

include p order geo in
theorem vanish (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 :=
  Positive.vanish (p:=p) hom wp pos all (HomogeneousRegular.regular hom wp pos all hd fin)
    order fin geo s hs δ low

def Admissible : Prop :=
  ∃ (L : List σ) (cover : ∀ i, i ∈ L) (distinct : L.Nodup),
    L.Pairwise (fun i j => d i ≤ d j) ∧ Branches hom wp pos cover distinct fin

include p in
theorem tame (allowed : Admissible hom wp pos fin)
    (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 := by
  obtain ⟨L,cover,distinct,ord,branches⟩ := allowed
  exact vanish (p:=p) hom wp pos cover distinct ord fin branches s hs δ low
end
end R6.BranchTheorem
