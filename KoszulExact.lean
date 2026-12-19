import KoszulLift
namespace R6.KoszulExact
open KoszulCube Cancellation Sequence
variable {R : Type} [CommRing R]

theorem decompose (J : Ideal R) (a : R) (l : List R) (x : Cube R)
    (hx : InI (plus J a) l x) : ∃ v : Cube R, InI J l (x - a • v) := by
  have aux (t : List Bool) : ∃ y, t.length = l.length → x t - a*y ∈ J := by
    by_cases h : t.length = l.length
    · obtain ⟨y,hy⟩ := (memPlus J a _).mp (hx t h)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose v hv using aux
  exact ⟨v,hv⟩

-- Modulo J, a regular sequence of length r inside (l) kills homology
-- in all degrees strictly above length(l) - r.
theorem boundary (l : List R) (J : Ideal R) (s : List R) (reg : Seq J s)
    (inc : ∀ a ∈ s, a ∈ Ideal.ofList l) (n : ℕ) (gt : l.length < n+s.length)
    (x : Cube R) (hx : Low l n x) (cy : InI J l (D l x)) :
    ∃ v : Cube R, InI J l (x - D l v) := by
  induction s generalizing J n x with
  | nil =>
    refine ⟨0,?_⟩
    rw [zero,sub_zero]
    intro t ht
    rw [hx t ht (by have h := List.count_le_length (a:=true) (l:=t); simp at gt; omega)]
    exact J.zero_mem
  | cons a s ih =>
    rw [Sequence.Seq] at reg
    obtain ⟨y,ly,ey⟩ := KoszulLift.kill J l n x hx cy a (inc a List.mem_cons_self)
    have cy' : InI (plus J a) l (D l y) := by
      intro t ht
      exact (memPlus J a _).mpr ⟨x t,by
        have h := J.neg_mem (ey t ht)
        rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_sub] at h
        exact h⟩
    obtain ⟨z,hz⟩ := ih (plus J a) reg.2 (fun b hb => inc b (List.mem_cons_of_mem _ hb))
      (n+1) (by simp only [List.length_cons] at gt; omega) y ly cy'
    obtain ⟨v,hv⟩ := decompose J a l _ hz
    have hd := inside J l _ hv
    rw [sub,sub,square,sub_zero,scale] at hd
    refine ⟨v,?_⟩
    intro t ht
    apply reg.1
    have he := J.add_mem (ey t ht) (hd t ht)
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_add_sub_cancel] at he
    rw [Pi.sub_apply,mul_sub]
    exact he

theorem image (l : List R) (x : Cube R) (t : List Bool) : D l x t ∈ Ideal.ofList l := by
  induction l generalizing x t with
  | nil => exact Ideal.zero_mem _
  | cons a l ih =>
    rw [Ideal.ofList_cons]
    cases t with
    | nil => exact Ideal.zero_mem _
    | cons b t =>
      cases b
      · apply Submodule.add_mem
        · apply Submodule.mem_sup_left
          exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩
        · exact Submodule.mem_sup_right (ih (sl false x) t)
      · exact Submodule.mem_sup_right ((Ideal.ofList l).neg_mem (ih (sl true x) t))

def base : Cube R := fun t => if t.count true = 0 then 1 else 0

theorem dbase (l : List R) : D l base = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : sl true base = (0 : Cube R) := by funext t; simp [sl,base]
    have f : sl false base = (base : Cube R) := by funext t; simp [sl,base]
    rw [D,e,f,zero,ih,smul_zero,add_zero,neg_zero]
    funext t
    cases t with
    | nil => rfl
    | cons b t => cases b <;> rfl

theorem criterion (a : R) (l s : List R) (reg : Seq ⊥ s)
    (inc : ∀ b ∈ s, b ∈ Ideal.ofList (a::l)) (len : s.length = l.length+1) :
    Reg (Ideal.ofList l) a := by
  intro b hb
  obtain ⟨y,hyl,hy⟩ := KoszulLift.kill ⊥ l 0 base
    (by intro t _ h; omega) (by rw [dbase]; exact fun _ _ => Ideal.zero_mem _) _ hb
  let x : Cube R := join (-y) (b • base)
  have low : Low (a::l) 1 x := by
    rintro (_|⟨c,t⟩) ht h
    · simp at ht
    cases c
    · have hz : Low l 1 y := by
        exact hyl
      simp at h
      exact neg_eq_zero.mpr (hz t (by simpa using ht) (by simpa using h))
    · simp at h
  have cy : InI ⊥ (a::l) (D (a::l) x) := by
    rintro (_|⟨c,t⟩) ht
    · simp at ht
    cases c
    · change (a • b • (base : Cube R) + D l (-y)) t ∈ (⊥ : Ideal R)
      rw [neg,← mul_smul,← sub_eq_add_neg]
      exact hy t (by simpa using ht)
    · change (-D l (b • (base : Cube R))) t ∈ (⊥ : Ideal R)
      rw [scale,dbase,smul_zero,neg_zero]
      exact Ideal.zero_mem _
  obtain ⟨v,hv⟩ := boundary (a::l) ⊥ s reg inc 1 (by simp [len]) x low cy
  let t := List.replicate l.length false
  have eq : x (true::t) - D (a::l) v (true::t) = 0 := hv _ (by simp [t])
  have ev : x (true::t) = b := by simp [x,join,base,t,List.count_replicate]
  rw [ev,sub_eq_zero] at eq
  rw [eq]
  exact (Ideal.ofList l).neg_mem (image l (sl true v) t)
end R6.KoszulExact
