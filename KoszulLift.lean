import KoszulCube
namespace R6.KoszulLift
open KoszulCube Cancellation
variable {R : Type} [CommRing R]

theorem linear (i : ℕ) (x y : Cube R) (a : R) :
    W i (x + a • y) = W i x + a • W i y := by
  induction i generalizing x y with
  | zero =>
    funext t
    cases t with
    | nil => simp [W,join]
    | cons b t => cases b <;> simp [W,join,sl]
  | succ i ih =>
    have e (b : Bool) : sl b (x + a • y) = sl b x + a • sl b y := rfl
    funext t
    cases t with
    | nil => simp [W,join]
    | cons b t =>
      cases b <;> simp only [W,join,e,ih,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]; ring

theorem negW (i : ℕ) (x : Cube R) : W i (-x) = -W i x := by
  have e := linear i (0 : Cube R) 0 1
  have z : W i (0 : Cube R) = 0 := by simpa using e.symm
  simpa [z] using linear i 0 x (-1)

theorem inside (J : Ideal R) (l : List R) (i : ℕ) (x : Cube R) (h : InI J l x) :
    InI J l (W i x) := by
  induction i generalizing l x with
  | zero =>
    rintro (_|⟨b,t⟩) ht
    · exact J.zero_mem
    cases b
    · exact J.zero_mem
    · exact h (false::t) ht
  | succ i ih =>
    rintro (_|⟨b,t⟩) ht
    · exact J.zero_mem
    cases l with
    | nil => simp at ht
    | cons a l =>
      simp only [List.length_cons,Nat.succ.injEq] at ht
      have hs (b : Bool) : InI J l (sl b x) := fun u hu => h (b::u) (by simp [hu])
      cases b
      · exact ih l _ (hs false) t ht
      · exact J.neg_mem (ih l _ (hs true) t ht)

theorem homotopy (l : List R) (a : R) (ha : a ∈ l) :
    ∃ i : ℕ, ∀ (x : Cube R) (t : List Bool), t.length = l.length →
      D l (W i x) t + W i (D l x) t = a * x t := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · refine ⟨0,?_⟩
      rintro x (_|⟨c,t⟩) ht
      · simp at ht
      cases c
      · change a * x (false::t) + D l 0 t + 0 = _
        rw [zero,Pi.zero_apply,add_zero,add_zero]
      · change -(D l (sl false x) t) + (a*x (true::t) + D l (sl false x) t) = _
        ring
    obtain ⟨i,hi⟩ := ih h
    refine ⟨i+1,?_⟩
    rintro x (_|⟨c,t⟩) ht
    · simp at ht
    simp only [List.length_cons,Nat.succ.injEq] at ht
    cases c
    · change b * -(W i (sl true x) t) + D l (W i (sl false x)) t +
        W i (b • sl true x + D l (sl false x)) t = a * sl false x t
      rw [add_comm (b • _),linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← hi _ t ht]
      ring
    · change -(D l (-W i (sl true x)) t) + -(W i (-D l (sl true x)) t) = a * sl true x t
      rw [KoszulCube.neg,negW,Pi.neg_apply,Pi.neg_apply,neg_neg,neg_neg,hi _ t ht]

theorem kill (J : Ideal R) (l : List R) (n : ℕ) (x : Cube R)
    (low : Low l n x) (cycle : InI J l (D l x)) (a : R) (ha : a ∈ Ideal.ofList l) :
    ∃ y : Cube R, Low l (n+1) y ∧ InI J l (a • x - D l y) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,hi⟩ := homotopy l a ha
    refine ⟨W i x,raise l n i x low,?_⟩
    intro t ht
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← hi x t ht,add_sub_cancel_left]
    exact inside J l i _ cycle t ht
  | zero => exact ⟨0,fun _ _ _ => rfl,by rw [zero_smul,zero,sub_zero]; exact fun _ _ => J.zero_mem⟩
  | add a b _ _ h g =>
    obtain ⟨y,ly,ey⟩ := h
    obtain ⟨z,lz,ez⟩ := g
    refine ⟨y+z,fun t ht e => by rw [Pi.add_apply,ly t ht e,lz t ht e,add_zero],?_⟩
    have add : D l (y+z) = D l y + D l z := by simpa using KoszulCube.linear l y z 1
    rw [add,add_smul,add_sub_add_comm]
    exact fun t ht => J.add_mem (ey t ht) (ez t ht)
  | smul r a _ h =>
    obtain ⟨y,ly,ey⟩ := h
    refine ⟨r • y,fun t ht e => by rw [Pi.smul_apply,ly t ht e,smul_zero],?_⟩
    rw [smul_eq_mul,mul_smul,scale,← smul_sub]
    exact fun t ht => J.mul_mem_left _ (ey t ht)
end R6.KoszulLift
