import Tower

namespace R6.Coordinates
open Tower Division

-- Coordinates in the h variable. A may itself be a truncated coefficient
-- ring. No integral-domain hypothesis on A is used.
structure Chart (R C J A : Type) [Zero C] [Zero A] (h : C → C) (q : Nat) where
  t : R → R
  c : R → J → Nat → A
  ext : ∀ x y, (∀ i n, c x i n = c y i n) → x = y
  constant : ∀ x i, c (t x) i 0 = 0
  shift : ∀ x i n, c (t x) i (n+1) = c x i n
  tail : R → R
  drop : ∀ x i n, c (tail x) i n = c x i (n+1)
  π : R → C
  onto : ∀ y, ∃ x, π x = y
  equivariant : ∀ x, π (t x) = h (π x)
  coeff : C → J → Nat → A
  detect : ∀ y, y = 0 ↔ ∀ i n, n < q → coeff y i n = 0
  truncate : ∀ x i n, n < q → coeff (π x) i n = c x i n

variable {R C J A : Type} [Zero C] [Zero A] {h : C → C} {q : Nat}

theorem divisible (U : Chart R C J A h q) (x : R) (m : Nat) :
    (∀ i n, n < m → U.c x i n = 0) ↔ ∃ z, x = iter U.t m z := by
  induction m generalizing x with
  | zero =>
    constructor
    · exact fun _ => ⟨x,rfl⟩
    · intro _ i n lt
      omega
  | succ m ih =>
    constructor
    · intro van
      have fac : x = U.t (U.tail x) := by
        apply U.ext
        intro i n
        cases n with
        | zero => rw [U.constant, van i 0 (Nat.succ_pos _)]
        | succ n => rw [U.shift, U.drop]
      have small : ∀ i n, n < m → U.c (U.tail x) i n = 0 := by
        intro i n lt
        rw [U.drop, van i _ (Nat.succ_lt_succ lt)]
      obtain ⟨z,hz⟩ := (ih _).mp small
      exact ⟨z,fac.trans (congrArg U.t hz)⟩
    · rintro ⟨z,rfl⟩ i n lt
      cases n with
      | zero => exact U.constant _ _
      | succ n =>
        rw [iter, U.shift]
        exact (ih _).mpr ⟨z,rfl⟩ i n (Nat.lt_of_succ_lt_succ lt)

theorem kernel (U : Chart R C J A h q) (x : R) :
    U.π x = 0 ↔ ∃ z, x = iter U.t q z := by
  rw [U.detect, ← divisible U]
  constructor
  · intro van i n lt
    rw [← U.truncate _ _ _ lt]
    exact van i n lt
  · intro van i n lt
    rw [U.truncate _ _ _ lt]
    exact van i n lt

def toCover (U : Chart R C J A h q) : Cover C h q where
  R := R
  mul := U.t
  regular := regularByCoefficients U.t U.c U.ext U.shift
  π := U.π
  onto := U.onto
  equivariant := U.equivariant
  kernel := kernel U

-- The entire annihilator identity, including n=0 and n=q.
theorem annQuotient (P : Cover C h q) {n : Nat} (hn : n ≤ q) (x : C) :
    iter h n x = 0 ↔ ∃ y, x = iter h (q-n) y := by
  obtain ⟨a,rfl⟩ := P.onto x
  constructor
  · intro e
    rw [← commute _ _ _ P.equivariant, P.kernel] at e
    obtain ⟨b,hb⟩ := (ann P.regular q n hn a).mp e
    exact ⟨P.π b,(congrArg P.π hb).trans (commute _ _ _ P.equivariant _ _)⟩
  · rintro ⟨y,hy⟩
    rw [hy, ← join, Nat.sub_add_cancel hn, nil P]

theorem chartAnn (U : Chart R C J A h q) {n : Nat} (hn : n ≤ q) (x : C) :
    iter h n x = 0 ↔ ∃ y, x = iter h (q-n) y :=
  annQuotient (toCover U) hn x

-- For the low part of B_j -> C_j, a basis monomial is discarded
-- if an exponent in any surviving polynomial variable is at least q.
structure GradedChart (B C J K A : Type) [Zero A] (φ : B → C)
    (grade : Int → B → Prop) (q : Nat) (d : Int) where
  c : B → J → A
  ext : ∀ x y, (∀ i, c x i = c y i) → x = y
  weight : J → Int
  exponent : J → K → Nat
  cost : ∀ i k, (exponent i k : Int)*d ≤ weight i
  homogeneous : ∀ a x, grade a x → ∀ i, weight i ≠ a → c x i = 0
  kept : C → J → A
  truncate : ∀ x i, (∀ k, exponent i k < q) → kept (φ x) i = c x i

variable {B K : Type} {φ : B → C} {grade : Int → B → Prop} {d : Int}
omit [Zero C] in
theorem lowInjective (U : GradedChart B C J K A φ grade q d) (pos : 0 ≤ d)
    (a : Int) (lt : a < (q : Int)*d) (x y : B) (gx : grade a x)
    (gy : grade a y) (e : φ x = φ y) : x = y := by
  apply U.ext
  intro i
  by_cases hi : U.weight i = a
  · have small : ∀ k, U.exponent i k < q := by
      intro k
      apply Nat.lt_of_not_ge
      intro big
      have big' : (q : Int) ≤ (U.exponent i k : Int) := by omega
      have le := Int.le_trans (Int.mul_le_mul_of_nonneg_right big' pos) (U.cost i k)
      omega
    rw [← U.truncate x i small, ← U.truncate y i small, e]
  · rw [U.homogeneous _ _ gx i hi, U.homogeneous _ _ gy i hi]

end R6.Coordinates
