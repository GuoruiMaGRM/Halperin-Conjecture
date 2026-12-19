import BranchLength
import SmallDegree
namespace R6.MainB
open MvPolynomial TwoStep Canonical
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [CharP k p]
local notation "S" => MvPolynomial σ k

set_option maxHeartbeats 650000 in
theorem criterion {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
    {J : Ideal (MvPolynomial σ k)} (w : σ → ℕ) (l : List S)
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (eq : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (S ⧸ J))
    (lt : Module.finrank k (S ⧸ J) < p)
    (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) : LocalPass.Criterion l D tail := by
  intro M
  letI := algV D M k
  rw [ringChar.eq k p]
  exact SmallDegree.tame (A:=MvPolynomial (Fin l.length) k)
    (L:=IsLocalRing.ResidueField (V D M)) (inj:=LocalPass.residueIndependent l D tail M)
    (Normalization.positive tail M) (BranchLength.product w l hom eq fin D tail M) lt

theorem sorted (d : σ → ℕ) :
    ∃ L : List σ, (∀ i, i ∈ L) ∧ L.Nodup ∧ L.Pairwise (fun i j => d i ≤ d j) := by
  let l := (Finset.univ : Finset σ).toList
  let r := fun i j => decide (d i ≤ d j)
  have perm := List.mergeSort_perm l r
  refine ⟨l.mergeSort r,fun i => perm.mem_iff.mpr (by simp [l]),
    perm.nodup_iff.mpr (Finset.nodup_toList _),?_⟩
  have tr : ∀ a b c, r a b = true → r b c = true → r a c = true := by
    simp only [r,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have tot : ∀ a b, (r a b || r b a) = true := by
    simp only [r,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  simpa only [r,decide_eq_true_eq] using List.sorted_mergeSort tr tot l

variable {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
    (lt : Module.finrank k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) < p)

include lt in
theorem admissible : BranchTheorem.Admissible hom wp pos fin := by
  obtain ⟨O,all,hd,order⟩ := sorted d
  refine ⟨O,all,hd,order,?_⟩
  intro P i l h
  have e : O.map f = P.map f ++ f i :: l.map f := by rw [h,List.map_append,List.map_cons]
  apply criterion w _ _ _ fin lt
  · rw [← e]
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨d j,pos j,hom j⟩
  · rw [← e]
    unfold Ideal.ofList
    congr 1
    ext x
    simp [List.mem_map,all,Set.mem_range]

include hom wp pos fin lt in
theorem vanish (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 := by
  letI : NeZero p := ⟨(lt_of_le_of_lt (Nat.zero_le _) lt).ne'⟩
  letI := CharP.char_is_prime_of_pos k p
  exact BranchTheorem.tame (p:=p) hom wp pos fin (admissible hom wp pos fin lt) s hs δ low
end
end R6.MainB
