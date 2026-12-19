import Init
namespace R6.Division
variable {A : Type}

-- H is multiplication by h on representatives, or componentwise on columns.
def iter (H : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => H (iter H n x)

theorem join (H : A → A) (n m : Nat) (x : A) :
    iter H (m+n) x = iter H n (iter H m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg H ih

-- R6 lines 799–808. No cancellation in the truncated ring.
theorem cancel {H : A → A} (reg : ∀ x y, H x = H y → x = y)
    (n : Nat) (x y : A) (e : iter H n x = iter H n y) : x = y := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (reg _ _ e)

-- R6 (ann) on representatives in R'_j. Equality modulo h^q means
-- that the left side is in the image of H^q.
theorem ann {H : A → A} (reg : ∀ x y, H x = H y → x = y)
    (q n : Nat) (hn : n ≤ q) (x : A) :
    (∃ z, iter H n x = iter H q z) ↔ ∃ z, x = iter H (q-n) z := by
  have factor (z : A) : iter H q z = iter H n (iter H (q-n) z) := by
    exact (congrArg (fun i => iter H i z) (Nat.sub_add_cancel hn).symm).trans
      (join H n (q-n) z)
  constructor
  · intro h
    obtain ⟨z, e⟩ := h
    exact ⟨z, cancel reg n _ _ (e.trans (factor z))⟩
  · intro h
    obtain ⟨z, e⟩ := h
    exact ⟨z, (congrArg (iter H n) e).trans (factor z).symm⟩

theorem ann_image {H : A → A} (reg : ∀ x y, H x = H y → x = y)
    (q n : Nat) (hn : n < q) (x : A)
    (h : ∃ z, iter H n x = iter H q z) : ∃ y, x = H y := by
  obtain ⟨z, e⟩ := (ann reg q n (Nat.le_of_lt hn) x).mp h
  cases he : q-n with
  | zero => exact False.elim ((Nat.ne_of_gt (Nat.sub_pos_of_lt hn)) he)
  | succ k =>
    rw [he] at e
    exact ⟨iter H k z, e⟩

-- Lines 764–776. Produce a primitive column directly by bounded recursion.
theorem primitive (H : A → A) (v : A) (q : Nat)
    (stop : ¬ ∃ w, v = iter H q w) :
    ∃ n, n < q ∧ ∃ w, v = iter H n w ∧ ¬ ∃ u, w = H u := by
  induction q with
  | zero => exact False.elim (stop ⟨v, rfl⟩)
  | succ q ih =>
    by_cases h : ∃ w, v = iter H q w
    · obtain ⟨w, e⟩ := h
      refine ⟨q, Nat.lt_succ_self q, w, e, ?_⟩
      intro t
      obtain ⟨u, hu⟩ := t
      have eq : iter H (q+1) u = iter H q (H u) := by
        rw [Nat.add_comm q 1]
        exact join H q 1 u
      exact stop ⟨u, e.trans ((congrArg (iter H q) hu).trans eq.symm)⟩
    · obtain ⟨n, hn, hw⟩ := ih h
      exact ⟨n, Nat.lt_succ_of_lt hn, hw⟩

-- Simultaneous division for a family of rows. On representatives the
-- vanishing condition is membership in im(K^q), not literal zero.
theorem divideRows {B I : Type} (H : A → A) (K : B → B)
    (reg : ∀ x y, K x = K y → x = y)
    (row : I → A → B) (linear : ∀ i x, row i (H x) = K (row i x))
    (v : A) (q : Nat) (nz : ¬ ∃ w, v = iter H q w)
    (van : ∀ i, ∃ z, row i v = iter K q z) :
    ∃ n, n < q ∧ ∃ w, v = iter H n w ∧ (¬ ∃ u, w = H u) ∧
      ∀ i, ∃ y, row i w = K y := by
  obtain ⟨n, hn, w, e, hw⟩ := primitive H v q nz
  refine ⟨n, hn, w, e, hw, ?_⟩
  intro i
  have comm (m : Nat) : row i (iter H m w) = iter K m (row i w) := by
    induction m with
    | zero => rfl
    | succ m ih => exact (linear i _).trans (congrArg K ih)
  obtain ⟨z, hz⟩ := van i
  exact ann_image reg q n hn _ ⟨z, (comm n).symm.trans ((congrArg (row i) e.symm).trans hz)⟩
end R6.Division
