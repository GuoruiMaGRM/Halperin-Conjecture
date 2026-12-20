import Standard.Cup
import Standard.Differential
noncomputable section
namespace Standard
open Filtration
variable {X B : TopCat.{0}} {m n k : ℕ} {p : C(X,B)} {x : X}
    {u : Cube X n} {s : Finset (Fin n)} (h : s.card = m)

theorem sideBased (hu : based x u) {a : unitInterval} (ha : a = 0 ∨ a = 1) :
    based x (u.comp (side s h a)) := by
  intro t ht
  apply hu
  intro i
  by_cases hi : i ∈ s
  · simpa only [side,ContinuousMap.coe_mk,dif_pos hi] using ht ((s.orderIsoOfFin h).symm ⟨i,hi⟩)
  · simpa only [side,ContinuousMap.coe_mk,dif_neg hi] using ha

/-- The final coordinate remains final on the face that retains it. -/
theorem sideDegenerate (i : Fin n) (hi : i ∈ s) (top : ∀ j, j ≤ i)
    (d : ∀ t v : Box n, (∀ j, j ≠ i → t j = v j) → u t = u v)
    (a : unitInterval) : degenerate (u.comp (side s h a)) := by
  refine ⟨(s.orderIsoOfFin h).symm ⟨i,hi⟩,?_,?_⟩
  · intro j
    apply (s.orderIsoOfFin h).le_iff_le.mp
    rw [OrderIso.apply_symm_apply]
    exact top _
  intro t v e
  apply d
  intro j hj
  by_cases hj' : j ∈ s
  · simp only [side,ContinuousMap.coe_mk,dif_pos hj']
    exact e _ (fun eq => hj (congrArg Subtype.val ((s.orderIsoOfFin h).symm.injective eq)))
  · simp only [side,ContinuousMap.coe_mk,dif_neg hj']

def initial (s : Finset (Fin n)) (k : ℕ) := s.filter (fun i => i.val < k)

theorem rankBound (i : Fin n) (hi : i ∈ s) (e : i.val < k) :
    ((s.orderIsoOfFin h).symm ⟨i,hi⟩).val < (initial s k).card := by
  let r := (s.orderIsoOfFin h).symm ⟨i,hi⟩
  have b : (Finset.Iic r).card ≤ (initial s k).card := by
    apply Finset.card_le_card_of_injOn (s.orderEmbOfFin h)
    · intro j hj
      have hj' : j ≤ r := Finset.mem_Iic.mp hj
      have le := (s.orderIsoOfFin h).monotone hj'
      unfold r at le
      rw [OrderIso.apply_symm_apply] at le
      exact Finset.mem_filter.mpr ⟨(s.orderIsoOfFin h j).property,lt_of_le_of_lt
        (show (s.orderEmbOfFin h j).val ≤ i.val from le) e⟩
    · exact (s.orderEmbOfFin h).injective.injOn
  simpa [Fin.card_Iic,r] using b

theorem sideFirst (hu : first p u k) (a : unitInterval) :
    first p (u.comp (side s h a)) (initial s k).card := by
  intro t v e
  apply hu
  intro i hi
  by_cases hh : i ∈ s
  · simp only [side,ContinuousMap.coe_mk,dif_pos hh]
    exact e _ (rankBound h i hh hi)
  · simp only [side,ContinuousMap.coe_mk,dif_neg hh]

theorem initialBound (s : Finset (Fin n)) (k : ℕ) :
    (initial s k).card + (initial sᶜ k).card ≤ k := by
  have d : Disjoint (initial s k) (initial sᶜ k) := by
    simp [Finset.disjoint_left,initial]
    exact fun _ ha _ hb => (hb ha).elim
  rw [← Finset.card_union_of_disjoint d,← Finset.card_range k]
  apply Finset.card_le_card_of_injOn Fin.val
  · intro i hi
    rw [Finset.mem_range]
    rw [Finset.card_range] at hi
    rcases Finset.mem_union.mp hi with l|l <;> exact (Finset.mem_filter.mp l).2
  · exact Fin.val_injective.injOn

variable {a : Raw X m} {b : Raw X n} {v : Cube X (m+n)}
theorem cupVanish
    (test : ∀ (t : Finset (Fin (m+n))) (ht : t.card = m) (hc : tᶜ.card = n),
      a (v.comp (side t ht 0)) = 0 ∨ b (v.comp (side tᶜ hc 1)) = 0) :
    cup a b v = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  split_ifs with ht hc
  · rcases test t ht hc with e|e <;> simp [e]
  all_goals rfl

theorem cupNormalized (ha : a ∈ normalized X m) (hb : b ∈ normalized X n) :
    cup a b ∈ normalized X (m+n) := by
  rintro v ⟨i,top,d⟩
  apply cupVanish
  intro t ht hc
  by_cases hi : i ∈ t
  · exact .inl (ha _ (sideDegenerate ht i hi top d 0))
  · exact .inr (hb _ (sideDegenerate hc i (Finset.mem_compl.mpr hi) top d 1))

theorem cupFiltered {i j : ℤ} (ha : a ∈ F p x i m) (hb : b ∈ F p x j n) :
    cup a b ∈ F p x (i+j) (m+n) := by
  intro v hv h
  apply cupVanish
  intro t ht hc
  have l := ha _ (sideBased ht hv (a := 0) (.inl rfl))
  have r := hb _ (sideBased hc hv (a := 1) (.inr rfl))
  rcases h with ⟨q,top,d⟩|⟨k,hk,e⟩
  · by_cases hq : q ∈ t
    · exact .inl (l (.inl (sideDegenerate ht q hq top d 0)))
    · exact .inr (r (.inl (sideDegenerate hc q (Finset.mem_compl.mpr hq) top d 1)))
  · have bnd := initialBound t k
    by_cases lt : ((initial t k).card : ℤ) < i
    · exact .inl (l (.inr ⟨_,lt,sideFirst ht e 0⟩))
    · exact .inr (r (.inr ⟨(initial tᶜ k).card,by omega,sideFirst hc e 1⟩))
end Standard
