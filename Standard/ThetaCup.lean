import Standard.ThetaCoords
noncomputable section
namespace Standard
namespace Singular
namespace Theta
variable {m n N : ℕ} {X : TopCat.{0}}

theorem blocked (t v : Box N) (j : Fin N) (a : t j = 0) (b : v j = 0)
    (h : ∀ i, i ≤ j → t i = v i) : theta N t = theta N v := by
  apply Subtype.ext
  funext i
  rw [coord,coord]
  by_cases le : i.val ≤ j.val
  · have e (k) (hk : k ≤ j.val) : pick t k = pick v k := by
      have lt : k < N := by omega
      rw [pick,pick,dif_pos lt,dif_pos lt,h _ (show (⟨k,lt⟩ : Fin N) ≤ j from hk)]
    rw [e i.val le,Finset.prod_congr (s₂:=Finset.range i.val) rfl
      (fun k hk => e k (le_trans (Finset.mem_range.mp hk).le le))]
  · have mem := Finset.mem_range.mpr (lt_of_not_ge le)
    have zt : pick t j.val = 0 := by simp [pick,j.isLt,a]
    have zv : pick v j.val = 0 := by simp [pick,j.isLt,b]
    rw [Finset.prod_eq_zero mem zt,Finset.prod_eq_zero mem zv,zero_mul,zero_mul]

theorem other (u : C(simplex (m+n),X)) (s : Finset (Fin (m+n))) (hs : s.card = m)
    (ne : s ≠ first m n) :
    degenerate ((u.comp (theta (m+n))).comp (side s hs 0)) := by
  have ex : ∃ i ∈ s, i ∉ first m n := by
    by_contra! h
    exact ne (Finset.eq_of_subset_of_card_le (fun i hi => h i hi) (by rw [hs,card]))
  obtain ⟨i,hi,ni⟩ := ex
  have ex' : ∃ j ∈ first m n, j ∉ s := by
    by_contra! h
    exact ne (Finset.eq_of_subset_of_card_le (fun k hk => h k hk) (by rw [hs,card])).symm
  obtain ⟨j,hj,nj⟩ := ex'
  have ji : j < i := Fin.lt_def.mpr (lt_of_lt_of_le (Finset.mem_filter.mp hj).2
    (show m ≤ i.val by simpa [first] using ni))
  let l := s.max' ⟨i,hi⟩
  have hl : l ∈ s := Finset.max'_mem _ _
  let e := s.orderIsoOfFin hs
  refine ⟨e.symm ⟨l,hl⟩,?_,?_⟩
  · intro k
    apply e.le_iff_le.mp
    rw [OrderIso.apply_symm_apply]
    exact Finset.le_max' s _ (e k).property
  intro t v he
  apply congrArg u
  have z (w : Box m) : side s hs 0 w j = 0 := by simp [side,nj]
  apply blocked _ _ j (z t) (z v)
  intro k hk
  simp only [side,ContinuousMap.coe_mk]
  split
  next km =>
    apply he
    intro eq
    have kl : k = l := congrArg Subtype.val (e.symm.injective eq)
    exact (not_le.mpr (lt_of_le_of_lt hk ji)) (kl.symm ▸ (Finset.le_max' s i hi : i ≤ l))
  next => rfl

theorem sign (m n : ℕ) : crossings (first m n) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_not_mem
  intro j hj
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp hj
  exact (Finset.mem_compl.mp mem) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    lt_trans lt (Finset.mem_filter.mp hi).2⟩)

theorem multiplicative : Multiplicative := by
  intro A i j a b
  funext u
  change cup a.val b.val (u.comp (theta (i+j))) = _
  unfold cup
  rw [Finset.sum_eq_single_of_mem (first i j) (Finset.mem_univ _)]
  · have l : (u.comp (theta (i+j))).comp (side _ (card i j) 0) =
        (u.comp (embed (front i j))).comp (theta i) := ContinuousMap.ext fun t => congrArg u (left j t)
    have r : (u.comp (theta (i+j))).comp (side _ (rest i j) 1) =
        (u.comp (embed (back i j))).comp (theta j) := ContinuousMap.ext fun t => congrArg u (right i t)
    rw [dif_pos (card i j),dif_pos (rest i j),l,r,sign,pow_zero,one_mul]
    rfl
  · intro s _ ne
    split_ifs with hs ht
    · rw [a.property _ (other u s hs ne),mul_zero,zero_mul]
    all_goals rfl
end Theta
end Singular
end Standard
