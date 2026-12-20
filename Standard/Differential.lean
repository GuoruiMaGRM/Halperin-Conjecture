import Standard.Filtration
noncomputable section
namespace Standard
variable {n : ℕ} {X B : TopCat.{0}}

theorem faceSame (i : Fin (n+1)) (a : unitInterval) (t : Box n) :
    face i a t i = a := Fin.insertNth_apply_same (α := fun _ => unitInterval) i a t
theorem faceOther (i : Fin (n+1)) (a : unitInterval) (t : Box n) (j : Fin n) :
    face i a t (i.succAbove j) = t j := Fin.insertNth_apply_succAbove (α := fun _ => unitInterval) i a t j

theorem faceExchange (u : Cube X (n+2)) (i j : Fin (n+1)) (h : i ≤ j)
    (a b : unitInterval) :
    (u.comp (face i.castSucc a)).comp (face j b) =
    (u.comp (face j.succ b)).comp (face i a) := by
  ext t
  simp only [ContinuousMap.comp_apply]
  congr 1
  funext k
  cases k using Fin.succAboveCases i.castSucc with
  | x =>
    rw [faceSame, ← Fin.succAbove_succ_of_le j i h, faceOther, faceSame]
  | p k =>
    rw [faceOther]
    cases k using Fin.succAboveCases j with
    | x => rw [Fin.succAbove_castSucc_of_le i j h, faceSame, faceSame]
    | p k =>
      have e : i.castSucc.succAbove (j.succAbove k) = j.succ.succAbove (i.succAbove k) := by
        simp only [Fin.succAbove]
        split_ifs <;> apply Fin.ext <;> simp only [Fin.lt_def, Fin.le_def, Fin.coe_castSucc, Fin.val_succ] at * <;> omega
      rw [e, faceOther, faceOther, faceOther]

theorem triangular (g : Fin (n+2) × Fin (n+1) → ℚ)
    (e : ∀ i j : Fin (n+1), i ≤ j → g (i.castSucc,j) = -g (j.succ,i)) :
    ∑ i, ∑ j, g (i,j) = 0 := by
  let s : Finset (Fin (n+2) × Fin (n+1)) := Finset.univ ×ˢ Finset.univ
  let P := fun a : Fin (n+2) × Fin (n+1) => a.1.val ≤ a.2.val
  have l (a) (h : a ∈ s.filter P) : a.1.val ≤ a.2.val := (Finset.mem_filter.mp h).2
  rw [← Finset.sum_product _ _ g, ← Finset.sum_filter_add_sum_filter_not s P,
    ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun a h => (a.2.succ,⟨a.1.val,lt_of_le_of_lt (l a h) a.2.isLt⟩)) ?_ ?_ ?_ ?_
  · intro a ha
    simp [s,P]
    exact Nat.lt_succ_of_le (l a ha)
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    simp [Fin.ext_iff] at h ⊢
    exact h.symm
  · rintro ⟨a,b⟩ h
    simp [s,P] at h
    refine ⟨(b.castSucc,⟨a.val-1,by omega⟩),by simp [s,P]; omega,?_⟩
    simp [Fin.ext_iff]
    omega
  · intro a h
    exact e ⟨a.1.val,lt_of_le_of_lt (l a h) a.2.isLt⟩ a.2 (l a h)

theorem deltaSquared (z : Raw X n) : delta X (n+1) (delta X n z) = 0 := by
  funext u
  simp only [delta, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply triangular (n := n) (fun a => (-1 : ℚ)^a.1.val *
    ((-1 : ℚ)^a.2.val * (z ((u.comp (face a.1 1)).comp (face a.2 1)) -
      z ((u.comp (face a.1 1)).comp (face a.2 0))) -
    (-1 : ℚ)^a.2.val * (z ((u.comp (face a.1 0)).comp (face a.2 1)) -
      z ((u.comp (face a.1 0)).comp (face a.2 0)))))
  intro i j h
  simp only [Fin.coe_castSucc,Fin.val_succ,pow_succ,faceExchange u i j h]
  ring

theorem deltaDegenerate {u : Cube X (n+1)} {z : Raw X n}
    (hz : ∀ i a, a = 0 ∨ a = 1 → degenerate (u.comp (face i a)) → z (u.comp (face i a)) = 0)
    (hu : degenerate u) : delta X n z u = 0 := by
  obtain ⟨j,top,hj⟩ := hu
  simp only [delta,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : j = i
  · subst j
    have e : u.comp (face i 1) = u.comp (face i 0) := by
      ext t
      apply hj
      intro k hk
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      rw [faceOther,faceOther]
    rw [e,sub_self,mul_zero]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  have d (a : unitInterval) : degenerate (u.comp (face i a)) := by
    -- Deleting an earlier coordinate leaves the final one final.
    refine ⟨l,fun k => Fin.succAbove_le_succAbove_iff.mp (top (i.succAbove k)),?_⟩
    intro s t e
    apply hj
    intro k hk
    cases k using Fin.succAboveCases i with
    | x => rw [faceSame,faceSame]
    | p k =>
      rw [faceOther,faceOther]
      exact e k (fun h => hk (congrArg _ h))
  rw [hz i 1 (.inr rfl) (d 1),hz i 0 (.inl rfl) (d 0),sub_self,mul_zero]

theorem deltaNormalized {z : Raw X n} (hz : z ∈ normalized X n) :
    delta X n z ∈ normalized X (n+1) :=
  fun _ hu => deltaDegenerate (fun _ _ _ => hz _) hu

theorem boundaryCycle : boundaries X n ≤ cycles X n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨deltaNormalized hz,deltaSquared z⟩

namespace Filtration
variable {p : C(X,B)} {x : X}

theorem basedFace {u : Cube X (n+1)} (hu : based x u) (i : Fin (n+1))
    {a : unitInterval} (ha : a = 0 ∨ a = 1) : based x (u.comp (face i a)) := by
  intro t ht
  apply hu
  intro j
  cases j using Fin.succAboveCases i with
  | x => rw [faceSame]; exact ha
  | p j => rw [faceOther]; exact ht j

theorem firstFace {k : ℕ} {u : Cube X (n+1)} (hu : first p u k) (i : Fin (n+1))
    (a : unitInterval) : first p (u.comp (face i a)) k := by
  intro s t h
  apply hu
  intro j hj
  cases j using Fin.succAboveCases i with
  | x => rw [faceSame,faceSame]
  | p j =>
    rw [faceOther,faceOther]
    apply h
    unfold Fin.succAbove at hj
    split at hj <;> simp only [Fin.coe_castSucc,Fin.val_succ] at hj <;> omega

theorem stable {j : ℤ} {z : Raw X n} (hz : z ∈ F p x j n) :
    delta X n z ∈ F p x j (n+1) := by
  intro u hu h
  rcases h with h|⟨k,hk,e⟩
  · exact deltaDegenerate (fun i _ ha d => hz _ (basedFace hu i ha) (.inl d)) h
  simp only [delta,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  have v (a : unitInterval) (ha : a = 0 ∨ a = 1) :=
    hz _ (basedFace hu i ha) (.inr ⟨k,hk,firstFace e i a⟩)
  rw [v 1 (.inr rfl),v 0 (.inl rfl),sub_self,mul_zero]

theorem imageClosed {j : ℤ} {z : Raw X n} (hz : z ∈ imageD p x j n) :
    delta X n z = 0 := by
  cases n with
  | zero =>
    have h : z = 0 := hz
    rw [h,map_zero]
  | succ n =>
    obtain ⟨y,_,rfl⟩ := hz
    exact deltaSquared y

theorem canonical (p : C(X,B)) (x : X) : Laws p x where
  cycle := by
    intro r i n _ z
    refine ⟨z.property.2,?_⟩
    change delta X (n+1) (delta X n z.val) ∈ F p x _ _
    rw [deltaSquared]
    exact Submodule.zero_mem _
  boundary := by
    intro r i n _ z hz
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hz
    rw [← e,map_add,imageClosed hv,add_zero]
    unfold N
    rw [imageD,Nat.cast_add,add_sub_cancel_right]
    exact le_sup_right (b := (F p x ((i:ℤ)+1) n).map (delta X n)) ⟨u,hu,rfl⟩

theorem pageSquared (r i n : ℕ) (hr : 2 ≤ r) (v : E p x r i n) :
    d (canonical p x) r (i+r) (n+1) hr (d (canonical p x) r i n hr v) = 0 := by
  obtain ⟨z,rfl⟩ := (relations p x r i n).mkQ_surjective v
  apply (exactClass p x (onCycles (canonical p x) r (i+r) (n+1) hr
    (onCycles (canonical p x) r i n hr z))).mpr
  change delta X (n+1) (delta X n z.val) ∈ _
  rw [deltaSquared]
  exact Submodule.zero_mem _
end Filtration
end Standard
