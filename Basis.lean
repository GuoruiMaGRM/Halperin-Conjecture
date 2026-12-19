import Start

namespace R6.Basis
open Start
variable {R J : Type} [Zero R] [Add R] [Mul R] {F : R → R}

-- Coordinates relative to the twisted R-module structure a • x = x * F a.
-- A list stores a finite linear combination, allowing duplicate indices.
def expand (F : R → R) (b : J → R) : List (J × R) → R
  | [] => 0
  | (i,x)::l => b i * F x + expand F b l

structure Frame (J R : Type) [Zero R] [Add R] [Mul R] (F : R → R) where
  b : J → R
  one : J
  coord : R → J → R
  span : ∀ x, ∃ l, x = expand F b l
  zero : ∀ i, coord 0 i = 0
  add : ∀ x y i, coord (x+y) i = coord x i + coord y i
  diag : ∀ i x, coord (b i * F x) i = x
  off : ∀ i j x, i ≠ j → coord (b i * F x) j = 0
  unit : ∀ x, b one * F x = F x
  assoc : ∀ a b c : R, (a*b)*c = a*(b*c)
  distrib : ∀ a b c : R, (a+b)*c = a*c+b*c
  zeroMul : ∀ x : R, 0*x = 0

theorem scalar (U : Frame J R F) (p : Power R F) (j : J) (x y : R) :
    U.coord (x * F y) j = U.coord x j * y := by
  obtain ⟨l,rfl⟩ := U.span x
  induction l with
  | nil => rw [expand, U.zeroMul, U.zero, U.zeroMul]
  | cons a l ih =>
    obtain ⟨i,z⟩ := a
    rw [expand, U.distrib, U.add, U.add, U.distrib, ih, U.assoc, ← p.mul]
    by_cases e : i = j
    · subst j
      rw [U.diag, U.diag]
    · rw [U.off i j _ e, U.off i j _ e, U.zeroMul]

def toSplit (U : Frame J R F) (p : Power R F) : Split R F where
  P x := U.coord x U.one
  left x := (congrArg (fun z => U.coord z U.one) (U.unit x).symm).trans (U.diag _ _)
  zero := U.zero _
  add x y := U.add x y _
  mul x y := scalar U p _ x y

theorem idealTest {I : Type} (U : Frame J R F) (p : Power R F)
    (f : I → R) (x : R) :
    Member (fun i => F (f i)) (F x) ↔ Member f x :=
  ⟨contractIdeal (toSplit U p) f x, extendIdeal p f x⟩

-- Uniqueness of exponent splitting for each variable; no perfectness
-- is needed in the exponent calculation.
theorem exponentSplit {I : Type} (q : Nat) (hq : 0 < q) (e : I → Nat) :
    ∃ a b : I → Nat, (∀ i, b i < q) ∧ (∀ i, e i = b i + q*a i) ∧
      ∀ u v : I → Nat, (∀ i, v i < q) → (∀ i, e i = v i + q*u i) →
      u = a ∧ v = b := by
  refine ⟨fun i => e i / q, fun i => e i % q,fun i => Nat.mod_lt _ hq,
    fun i => (Nat.mod_add_div _ _).symm, ?_⟩
  intro u v small eq
  have rem : v = fun i => e i % q := by
    funext i
    rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (small i)]
  refine ⟨?_,rem⟩
  funext i
  have h := eq i
  rw [rem] at h
  have h' := Nat.mod_add_div (e i) q
  exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel (h.symm.trans h'.symm))

end R6.Basis
