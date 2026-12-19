import SmallRing
namespace R6.RadicalFamily
open MvPolynomial
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}

def allowed (w d : σ → ℕ) (P : List σ) : Set σ :=
  {j | ∃ a ∈ P, w j ≤ d a}

theorem prefixGenerators (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (P : List σ) :
    ∃ H : Set S, H.Finite ∧ Ideal.span H = (Ideal.ofList (P.map f)).radical ∧
      (∀ x ∈ H, ∀ j ∈ x.vars, j ∈ allowed w d P) ∧ (P = [] → H = ∅) := by
  by_cases e : P = []
  · subst P
    refine ⟨∅,Set.finite_empty,?_,by simp,fun _ => rfl⟩
    rw [List.map_nil,Ideal.ofList_nil,Ideal.span_empty]
    exact (nilradical_eq_zero S).symm
  obtain ⟨H,fin,eq,low⟩ := SmallRing.generators (allowed w d P) (P.map f) (by
    intro x hx j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ⟨a,ha,SmallRing.weight (hom a) j hj⟩)
  exact ⟨H,fin,eq,low,fun h => (e h).elim⟩

theorem family (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (all : ∀ i, i ∈ O) (order : O.Pairwise (fun i j => d i ≤ d j)) :
    ∃ G : ℕ → Set S, G 0 = ∅ ∧ G O.length = Set.range X ∧ (∀ n, (G n).Finite) ∧
      LocalPass.Generators O f G ∧
      ∀ P i l, O = P ++ i::l → ∀ x ∈ G P.length, ∀ j ∈ x.vars, w j ≤ d i := by
  classical
  choose H fin gen low zero using prefixGenerators hom
  let G : ℕ → Set S := fun n => if n = O.length then Set.range X else H (O.take n)
  have eq (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l) : G P.length = H P := by
    have ne : P.length ≠ O.length := by rw [e,List.length_append,List.length_cons]; omega
    simp only [G,if_neg ne]
    rw [e,List.take_left]
  refine ⟨G,?_,by simp [G],?_,?_,?_⟩
  · by_cases e : 0 = O.length
    · rw [show G 0 = Set.range X from if_pos e]
      refine Set.Subset.antisymm ?_ (Set.empty_subset _)
      rintro _ ⟨i,rfl⟩
      exact ((Nat.ne_of_gt (List.length_pos_of_mem (all i))) e.symm).elim
    · exact (if_neg e).trans (zero _ (List.take_zero))
  · intro n
    unfold G
    split
    · exact Set.finite_range _
    · exact fin _
  · intro P i l e
    rw [eq P i l e]
    exact gen P
  · intro P i l e x hx j hj
    rw [eq P i l e] at hx
    obtain ⟨a,ha,le⟩ := low P x hx j hj
    rw [e] at order
    exact le.trans ((List.pairwise_append.mp order).2.2 a ha i List.mem_cons_self)
end
end R6.RadicalFamily
