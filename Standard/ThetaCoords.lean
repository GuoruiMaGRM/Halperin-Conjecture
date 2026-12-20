import Standard.ThetaBoundary
noncomputable section
namespace Standard
namespace Singular
namespace Theta
variable {m n N : ℕ}

def pick (t : Box N) (j : ℕ) : ℝ := if h : j < N then (t ⟨j,h⟩ : ℝ) else 0
theorem shift (t : Box (N+1)) (j : ℕ) : pick t (j+1) = pick (tail t) j := by
  simp only [pick,Nat.succ_lt_succ_iff,tail]
  split <;> rfl

theorem coord (t : Box N) (i : Fin (N+1)) :
    (theta N t).val i = (∏ j ∈ Finset.range i.val, pick t j) * (1 - pick t i.val) := by
  induction N with
  | zero =>
    have e : i = 0 := by omega
    subst i
    simp [theta,pick]
  | succ N ih =>
    rw [step]
    cases i using Fin.cases with
    | zero => simp [cone,pick]
    | succ j =>
      simp only [cone,Fin.cons_succ,Fin.val_succ,Finset.prod_range_succ',shift,ih]
      rw [show pick t 0 = (t 0 : ℝ) from dif_pos (Nat.zero_lt_succ _)]
      ring

def first (m n : ℕ) := Finset.univ.filter (fun i : Fin (m+n) => i.val < m)
theorem card (m n : ℕ) : (first m n).card = m := by
  apply Eq.trans _ (Finset.card_range m)
  apply Finset.card_bij (fun j _ => j.val)
  · intro j h; exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    have e := Finset.mem_range.mp hj
    exact ⟨⟨j,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩

theorem rest (m n : ℕ) : (first m n)ᶜ.card = n := by
  rw [Finset.card_compl,card,Fintype.card_fin];omega

theorem rankL (i : Fin (m+n)) (hi : i ∈ first m n) :
    (((first m n).orderIsoOfFin (card m n)).symm ⟨i,hi⟩).val = i.val := by
  rw [Shuffle.rank,Shuffle.cut]
  have h := (Finset.mem_filter.mp hi).2
  rw [show (first m n).filter (· < i) = Finset.Iio i from by
    ext j; simp [first];intro e;exact lt_trans e h,Fin.card_Iio]

theorem rankR (i : Fin (m+n)) (hi : i ∈ (first m n)ᶜ) :
    (((first m n)ᶜ.orderIsoOfFin (rest m n)).symm ⟨i,hi⟩).val = i.val-m := by
  rw [Shuffle.rank]
  have h : m ≤ i.val := by simpa [first] using hi
  have e : initial (first m n) i.val = first m n := by
    apply Finset.filter_true_of_mem
    intro a ha; exact lt_of_lt_of_le (Finset.mem_filter.mp ha).2 h
  have k := Shuffle.partition i.castSucc (first m n)
  rw [Fin.coe_castSucc,e,card] at k
  change (initial (first m n)ᶜ i.val).card = _
  omega

theorem leftPick (t : Box m) (j : ℕ) :
    pick (side _ (card m n) 0 t) j = pick t j := by
  unfold pick
  split
  next hj =>
    simp only [side,ContinuousMap.coe_mk]
    split
    next hm =>
      rw [dif_pos (show j < m from (Finset.mem_filter.mp hm).2)]
      exact congrArg (fun i => (t i : ℝ)) (Fin.ext (rankL _ hm))
    next hm =>
      have nt : ¬ j < m := fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      rw [dif_neg nt]; rfl
  next => rw [dif_neg (by omega)]

theorem rightPick (t : Box n) (j : ℕ) :
    pick (side _ (rest m n) 1 t) (m+j) = pick t j := by
  unfold pick
  split
  next hj =>
    have hm : (⟨m+j,hj⟩ : Fin (m+n)) ∈ (first m n)ᶜ := by simp [first]
    simp only [side,ContinuousMap.coe_mk,dif_pos hm,dif_pos (show j < n by omega)]
    exact congrArg (fun i => (t i : ℝ)) (Fin.ext (by rw [rankR]; simp))
  next => rw [dif_neg (by omega)]

theorem ones (t : Box n) (j : ℕ) (h : j < m) :
    pick (side _ (rest m n) 1 t) j = 1 := by
  have hj : j < m+n := by omega
  have hm : (⟨j,hj⟩ : Fin (m+n)) ∉ (first m n)ᶜ := by simp [first,h]
  simp only [pick,dif_pos hj,side,ContinuousMap.coe_mk,dif_neg hm]
  rfl

def front (m n : ℕ) : Fin (m+1) → Fin (m+n+1) := fun i => ⟨i.val,by omega⟩
def back (m n : ℕ) : Fin (n+1) → Fin (m+n+1) := fun i => ⟨m+i.val,by omega⟩

theorem embedAt {l : ℕ} (f : Fin (l+1) → Fin (N+1)) (hf : Function.Injective f)
    (v : simplex l) (i : Fin (l+1)) : (embed f v).val (f i) = v.val i := by
  simp [embed,hf.eq_iff]

theorem embedOff {l : ℕ} (f : Fin (l+1) → Fin (N+1)) (v : simplex l) (i : Fin (N+1))
    (h : ∀ j, f j ≠ i) : (embed f v).val i = 0 := by simp [embed,h]

theorem left (n : ℕ) (t : Box m) :
    theta (m+n) (side _ (card m n) 0 t) = embed (front m n) (theta m t) := by
  apply Subtype.ext
  funext i
  rw [coord]
  simp only [leftPick]
  by_cases h : i.val ≤ m
  · let j : Fin (m+1) := ⟨i.val,by omega⟩
    have hi : Function.Injective (front m n) := by intro a b e; exact Fin.ext (congrArg (fun k : Fin (m+n+1) => k.val) e)
    exact (coord t j).symm.trans (embedAt (front m n) hi _ j).symm
  · rw [embedOff _ _ _ (by intro j e; have ej : j.val = i.val := congrArg (fun a : Fin (m+n+1) => a.val) e;omega),Finset.prod_eq_zero
      (Finset.mem_range.mpr (show m < i.val by omega)) (show pick t m = 0 by simp [pick]),zero_mul]

theorem right (m : ℕ) (t : Box n) :
    theta (m+n) (side _ (rest m n) 1 t) = embed (back m n) (theta n t) := by
  apply Subtype.ext
  funext i
  by_cases h : i.val < m
  · rw [coord,ones t _ h,sub_self,mul_zero,embedOff _ _ _ (by intro j e; have ej : m+j.val = i.val := congrArg (fun a : Fin (m+n+1) => a.val) e;omega)]
  let j : Fin (n+1) := ⟨i.val-m,by omega⟩
  have eq : i = back m n j := Fin.ext (by simp [j,back];omega)
  have hi : Function.Injective (back m n) := by intro a b e; have eqb : m+a.val = m+b.val := congrArg (fun z : Fin (m+n+1) => z.val) e;omega
  rw [eq,embedAt _ hi,coord,coord]
  change (∏ k ∈ Finset.range (m+j.val), pick (side _ (rest m n) 1 t) k) *
    (1-pick (side _ (rest m n) 1 t) (m+j.val)) = _
  rw [Finset.prod_range_add,Finset.prod_eq_one (fun i h => ones t i (Finset.mem_range.mp h)),one_mul]
  simp only [rightPick]
end Theta
end Singular
end Standard
