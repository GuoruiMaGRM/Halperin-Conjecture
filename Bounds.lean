import Init
namespace R6.Bounds
-- R6 (bounde) and proof of Main Theorem B.
theorem branch {e f l p : Nat} (he : 0 < e) (hf : 0 < f)
    (ef : e*f ≤ l) (hp : l < p) :
    e < p ∧ f < p ∧ ¬ p ∣ e ∧ ¬ p ∣ f := by
  have lt := Nat.lt_of_le_of_lt ef hp
  have a : e < p := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right e hf) lt
  have b : f < p := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left f he) lt
  exact ⟨a, b, fun h => Nat.not_le_of_gt a (Nat.le_of_dvd he h),
    fun h => Nat.not_le_of_gt b (Nat.le_of_dvd hf h)⟩

theorem insep {p f r : Nat} (hf : ¬ p ∣ f) (h : p^r ∣ f) : p^r = 1 := by
  cases r with
  | zero => exact Nat.pow_zero p
  | succ i =>
    rw [Nat.pow_succ, Nat.mul_comm] at h
    exact False.elim (hf (Nat.dvd_trans (Nat.dvd_mul_right p _) h))

-- R6 (low), (lift). Use integers to retain negative degrees.
theorem low (q w d r : Int) (hq : 0 ≤ q) (hw : w ≤ d) (hr : 0 < r) :
    q*w-r < q*d :=
  Int.lt_of_lt_of_le (Int.sub_lt_self _ hr) (Int.mul_le_mul_of_nonneg_left hw hq)

-- R6 (uniform). The caller supplies a bound M for all M_j.
theorem growth {p : Nat} (h : 2 ≤ p) (n : Nat) : n+1 ≤ p^n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ]
    have a := Nat.mul_le_mul ih h
    rw [Nat.mul_two] at a
    exact Nat.le_trans (Nat.add_le_add (Nat.le_refl (n+1)) (Nat.succ_pos n)) a

theorem uniform {p : Nat} (hp : 2 ≤ p) (l M : Nat) :
    ∃ m r : Nat, 0 < r ∧ l ≤ p^r ∧ ∀ j ≤ M, l*(1+j) ≤ p^m := by
  refine ⟨l*(1+M), l+1, Nat.succ_pos _, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (growth hp _))
  · intro j hj
    exact Nat.le_trans (Nat.mul_le_mul_left l (Nat.add_le_add (Nat.le_refl 1) hj))
      (Nat.le_trans (Nat.le_succ _) (growth hp _))
end R6.Bounds
