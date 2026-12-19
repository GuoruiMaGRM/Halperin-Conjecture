import Standard.CupFilter
noncomputable section
namespace Standard
namespace Shuffle
variable {N m : ℕ} {X : TopCat.{0}}
def cut (s : Finset (Fin N)) (j : Fin N) := (s.filter (· < j)).card

theorem rank (s : Finset (Fin N)) (h : s.card = m) (i : Fin N) (hi : i ∈ s) :
    ((s.orderIsoOfFin h).symm ⟨i,hi⟩).val = cut s i := by
  let r := (s.orderIsoOfFin h).symm ⟨i,hi⟩
  rw [← Fin.card_Iio]
  apply Finset.card_bij (fun j _ => s.orderEmbOfFin h j)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨s.orderEmbOfFin_mem h j,?_⟩
    have e := (s.orderIsoOfFin h).strictMono (Finset.mem_Iio.mp hj)
    rw [OrderIso.apply_symm_apply] at e
    exact e
  · intro a _ b _ e
    exact (s.orderEmbOfFin h).injective e
  · intro j hj
    obtain ⟨hj,lt⟩ := Finset.mem_filter.mp hj
    refine ⟨(s.orderIsoOfFin h).symm ⟨j,hj⟩,Finset.mem_Iio.mpr
      ((s.orderIsoOfFin h).symm.strictMono lt),?_⟩
    rw [← Finset.coe_orderIsoOfFin_apply,OrderIso.apply_symm_apply]

def skip (i : Fin (N+1)) (s : Finset (Fin N)) := s.map i.succAboveEmb
def takeAt (i : Fin (N+1)) (s : Finset (Fin N)) := insert i (skip i s)

variable (i : Fin (N+1)) (s : Finset (Fin N))

theorem missing : i ∉ skip i s := by
  simp [skip,Fin.succAbove_ne]
theorem mem (j : Fin N) : i.succAbove j ∈ skip i s ↔ j ∈ s := by
  exact Finset.mem_map' i.succAboveEmb
theorem memTake (j : Fin N) : i.succAbove j ∈ takeAt i s ↔ j ∈ s := by
  simp [takeAt,mem,Fin.succAbove_ne]
theorem count : (skip i s).card = s.card := Finset.card_map _
theorem countTake : (takeAt i s).card = s.card+1 := by
  rw [takeAt,Finset.card_insert_of_not_mem (missing i s),count]
theorem compTake : (takeAt i s)ᶜ = skip i sᶜ := by
  ext j
  cases j using Fin.succAboveCases i with
  | x => simp [takeAt,missing]
  | p j => simp [mem,memTake]
theorem compSkip : (skip i s)ᶜ = takeAt i sᶜ := by
  simpa using (congrArg (fun t : Finset (Fin (N+1)) => tᶜ) (compTake i sᶜ)).symm


theorem cutSkip : cut (skip i s) i = (initial s i.val).card := by
  simp only [cut,skip,Finset.filter_map,Finset.card_map,initial]
  congr 1
  ext j
  simp only [Finset.mem_filter,Function.comp_apply,Fin.coe_succAboveEmb,Fin.succAbove_lt_iff_castSucc_lt]; rfl

theorem cutTake : cut (takeAt i s) i = (initial s i.val).card := by
  rw [← cutSkip,cut,takeAt,Finset.filter_insert]
  simp [cut]

theorem mono (a b : Fin N) : i.succAbove a < i.succAbove b ↔ a < b := by
  simp only [Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def,Fin.coe_castSucc,Fin.val_succ] at * <;> omega

theorem cutOther (j : Fin N) : cut (skip i s) (i.succAbove j) = cut s j := by
  simp only [cut,skip,Finset.filter_map,Finset.card_map]
  congr 1
  ext k
  simp [mono]

theorem cutExtra (j : Fin N) : cut (takeAt i s) (i.succAbove j) =
    cut s j + if j.val < i.val then 0 else 1 := by
  rw [← cutOther i s j,cut,takeAt,Finset.filter_insert]
  have e : i < i.succAbove j ↔ ¬ j.val < i.val := by
    simp only [Fin.succAbove]
    split_ifs <;> simp only [Fin.lt_def,Fin.coe_castSucc,Fin.val_succ] at * <;> omega
  by_cases h : j.val < i.val
  · simp [e,h,cut]
  · rw [if_pos (e.mpr h),Finset.card_insert_of_not_mem]
    · simp [cut,h]
    · exact fun hx => missing i s (Finset.mem_filter.mp hx).1

theorem partition : (initial s i.val).card + (initial sᶜ i.val).card = i.val := by
  have d : Disjoint (initial s i.val) (initial sᶜ i.val) := by
    simp [Finset.disjoint_left,initial]
    exact fun _ ha _ hb => (hb ha).elim
  rw [← Finset.card_union_of_disjoint d]
  refine Eq.trans ?_ (Finset.card_range i.val)
  apply Finset.card_bij (fun j _ => j.val)
  · intro j hj
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hj with h|h <;> exact (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have lt := Finset.mem_range.mp hj
    refine ⟨⟨j,by omega⟩,?_,rfl⟩
    simp [initial,lt,or_not]

theorem signLeft : crossings (takeAt i s) = (initial sᶜ i.val).card + crossings s := by
  change (∑ j ∈ takeAt i s, cut (takeAt i s)ᶜ j) = _
  rw [compTake,takeAt,Finset.sum_insert (missing i s),cutSkip]
  unfold skip
  rw [Finset.sum_map]
  exact congrArg _ (Finset.sum_congr rfl (fun j _ => cutOther i sᶜ j))

theorem signRight : crossings (skip i s) + (initial s i.val).card = crossings s + s.card := by
  change (∑ j ∈ skip i s, cut (skip i s)ᶜ j) + _ = _
  rw [compSkip,skip,Finset.sum_map]
  simp only [Fin.coe_succAboveEmb,cutExtra,Finset.sum_add_distrib]
  have a : (∑ j ∈ s, if j.val < i.val then 0 else 1 : ℕ) =
      (s.filter (fun j => ¬ j.val < i.val)).card := by
    rw [show (s.filter (fun j => ¬ j.val < i.val)).card = ∑ _j ∈ s.filter (fun j => ¬ j.val < i.val), (1:ℕ) by simp,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  rw [a,add_assoc,add_comm _ (initial s i.val).card]
  exact congrArg (crossings s + ·) (Finset.filter_card_add_filter_neg_card_eq_card _)

theorem sideSkip (h : s.card = m) (d : (skip i s).card = m) (a : unitInterval)
    (u : Cube X (N+1)) :
    u.comp (side (skip i s) d a) = (u.comp (face i a)).comp (side s h a) := by
  ext t
  simp only [ContinuousMap.comp_apply]
  congr 1
  funext j
  cases j using Fin.succAboveCases i with
  | x => rw [faceSame]; simp only [side,ContinuousMap.coe_mk,dif_neg (missing i s)]
  | p j =>
    rw [faceOther]
    by_cases hj : j ∈ s
    · simp only [side,ContinuousMap.coe_mk,dif_pos hj,dif_pos ((mem i s j).mpr hj)]
      apply congrArg t
      apply Fin.ext
      rw [rank,rank,cutOther]
    · simp only [side,ContinuousMap.coe_mk,dif_neg hj,dif_neg (mt (mem i s j).mp hj)]

theorem sideTake (h : s.card = m) (d : (takeAt i s).card = m+1)
    (a b : unitInterval) (u : Cube X (N+1)) (hi : i ∈ takeAt i s) :
    (u.comp (side (takeAt i s) d a)).comp
      (face (((takeAt i s).orderIsoOfFin d).symm ⟨i,hi⟩) b) =
      (u.comp (face i b)).comp (side s h a) := by
  ext t
  simp only [ContinuousMap.comp_apply]
  congr 1
  funext j
  cases j using Fin.succAboveCases i with
  | x =>
    rw [faceSame]
    simp only [side,ContinuousMap.coe_mk,dif_pos hi,faceSame]
  | p j =>
    rw [faceOther]
    by_cases hj : j ∈ s
    · have hm := (memTake i s j).mpr hj
      let l := ((takeAt i s).orderIsoOfFin d).symm
      let r := (s.orderIsoOfFin h).symm
      have e : l ⟨i.succAbove j,hm⟩ = (l ⟨i,hi⟩).succAbove (r ⟨j,hj⟩) := by
        have c : (r ⟨j,hj⟩).castSucc < l ⟨i,hi⟩ ↔ j.val < i.val := by
          change (r ⟨j,hj⟩).val < (l ⟨i,hi⟩).val ↔ _
          unfold l r
          rw [rank _ d,cutTake]
          refine ⟨fun hl => ?_,rankBound h j hj⟩
          rw [rank] at hl
          by_contra bad
          apply (not_le_of_gt hl)
          apply Finset.card_le_card
          intro q hq
          obtain ⟨hq,hlt⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hq,show q.val < j.val by omega⟩
        apply Fin.ext
        by_cases g : j.val < i.val
        · rw [Fin.succAbove_of_castSucc_lt _ _ (c.mpr g)]
          simp only [l,r,rank,cutExtra,if_pos g,Fin.coe_castSucc,add_zero]
        · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt (mt c.mp g))]
          simp only [l,r,rank,cutExtra,if_neg g,Fin.val_succ]
      simp only [side,ContinuousMap.coe_mk,dif_pos hm,dif_pos hj]
      unfold l r at e
      rw [e,faceOther]
    · simp only [side,ContinuousMap.coe_mk,dif_neg hj,dif_neg (mt (memTake i s j).mp hj)]

def dropAt (t : Finset (Fin (N+1))) := Finset.univ.filter (fun j => i.succAbove j ∈ t)

theorem splitSum (f : Finset (Fin (N+1)) → ℚ) :
    ∑ t, f t = ∑ s, (f (takeAt i s) + f (skip i s)) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t => i ∈ t),Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_bij' (fun t _ => dropAt i t) (fun s _ => takeAt i s)
      (fun _ _ => Finset.mem_univ _) (by simp [takeAt]) ?_ ?_ ?_
    · intro t ht
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [takeAt,(Finset.mem_filter.mp ht).2]
      | p j => simp [memTake,dropAt]
    · intro t _
      ext j
      simp [dropAt,memTake]
    · intro t ht
      congr 1
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [takeAt,(Finset.mem_filter.mp ht).2]
      | p j => simp [memTake,dropAt]
  · refine Finset.sum_bij' (fun t _ => dropAt i t) (fun s _ => skip i s)
      (fun _ _ => Finset.mem_univ _) (by simp [missing]) ?_ ?_ ?_
    · intro t ht
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [missing,(Finset.mem_filter.mp ht).2]
      | p j => simp [mem,dropAt]
    · intro t _
      ext j
      simp [dropAt,mem]
    · intro t ht
      congr 1
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [missing,(Finset.mem_filter.mp ht).2]
      | p j => simp [mem,dropAt]
end Shuffle
end Standard
