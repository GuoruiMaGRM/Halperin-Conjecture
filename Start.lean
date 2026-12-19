import Tower
import Transfer

namespace R6.Start
open Tower Transfer
variable {I R : Type} [Zero R] [Add R] [Mul R]

-- Membership in a finitely generated ideal, with repeated terms allowed.
def Member (f : I → R) (x : R) : Prop :=
  ∃ l : List (R × I), x = sumProducts (l.map fun t => (t.1, f t.2))

-- A left inverse of Frobenius, semilinear over its image.
structure Split (R : Type) [Zero R] [Add R] [Mul R] (F : R → R) where
  P : R → R
  left : ∀ x, P (F x) = x
  zero : P 0 = 0
  add : ∀ x y, P (x+y) = P x + P y
  mul : ∀ x y, P (x * F y) = P x * y

variable {F : R → R}
theorem projectSum (s : Split R F) (f : I → R) (l : List (R × I)) :
    s.P (sumProducts (l.map fun t => (t.1, F (f t.2)))) =
    sumProducts (l.map fun t => (s.P t.1, f t.2)) := by
  induction l with
  | nil => exact s.zero
  | cons a l ih =>
    simp only [List.map_cons, sumProducts, s.add, s.mul, ih]

theorem contractIdeal (s : Split R F) (f : I → R) (x : R)
    (hx : Member (fun i => F (f i)) (F x)) : Member f x := by
  obtain ⟨l,hl⟩ := hx
  refine ⟨l.map (fun t => (s.P t.1,t.2)), ?_⟩
  rw [List.map_map]
  exact (s.left x).symm.trans ((congrArg s.P hl).trans (projectSum s f l))

structure Power (R : Type) [Zero R] [Add R] [Mul R] (F : R → R) where
  zero : F 0 = 0
  add : ∀ x y, F (x+y) = F x + F y
  mul : ∀ x y, F (x*y) = F x * F y

theorem mapSum (s : Power R F) (f : I → R) (l : List (R × I)) :
    F (sumProducts (l.map fun t => (t.1, f t.2))) =
    sumProducts (l.map fun t => (F t.1, F (f t.2))) := by
  induction l with
  | nil => exact s.zero
  | cons a l ih => simp only [List.map_cons, sumProducts, s.add, s.mul, ih]

theorem extendIdeal (s : Power R F) (f : I → R) (x : R) (hx : Member f x) :
    Member (fun i => F (f i)) (F x) := by
  obtain ⟨l,hl⟩ := hx
  refine ⟨l.map (fun t => (F t.1,t.2)), ?_⟩
  rw [List.map_map]
  exact (congrArg F hl).trans (mapSum s f l)

-- A polynomial column satisfying the relations before applying Frobenius.
structure Input (S : Stage I) (w : I → Int) (q : Nat)
    (F : R → R) (f : I → R) where
  pow : Power R F
  split : Split R F
  empty : S.G → False
  reduce : R → S.C
  kernel : ∀ x, reduce x = 0 ↔ Member (fun i => F (f i)) x
  degree : Int → R → Prop
  graded : ∀ a x, degree a x →
    S.proj ((q : Int)*a) (reduce (F x)) = reduce (F x)
  relation : I → (I → R) → R
  pair : ∀ i y, S.eqn i (fun j => reduce (F (y j))) = reduce (F (relation i y))

variable {S : Stage I} {w : I → Int} {q N : Nat} {f : I → R}
theorem initial (A : Input S w q F f) (hq : 0 < q) (s : Int) (hs : 0 < s)
    (y : I → R) (deg : ∀ i, A.degree (w i-s) (y i))
    (rel : ∀ i, Member f (A.relation i y)) (nz : ¬ ∀ i, Member f (y i)) :
    Good S w q := by
  let v := fun i => A.reduce (F (y i))
  let ρ := (q : Int)*s
  have hom : ∀ i, S.proj ((q : Int)*w i-ρ) (v i) = v i := by
    intro i
    unfold ρ
    rw [← Int.mul_sub]
    exact A.graded _ _ (deg i)
  have lifts := fun i => S.lift _ _ (hom i)
  refine ⟨ρ,v,fun i => Classical.choose (lifts i),Int.mul_pos (by omega) hs,
    ?_,hom,fun i => (Classical.choose_spec (lifts i)).1,
    fun i => (Classical.choose_spec (lifts i)).2,?_,fun g => False.elim (A.empty g)⟩
  · intro all
    exact nz fun i => contractIdeal A.split _ _ ((A.kernel _).mp (all i))
  · intro i
    unfold v
    rw [A.pair, A.kernel]
    exact extendIdeal A.pow _ _ (rel i)

theorem columnVanishing (D : Chain I w q N)
    (tr : ∀ j hj, Tower.Transfer (D.step j hj))
    (A : Input (D.stage 0) w q F f) (hq : 0 < q) (s : Int) (hs : 0 < s)
    (y : I → R) (deg : ∀ i, A.degree (w i-s) (y i))
    (rel : ∀ i, Member f (A.relation i y)) : ∀ i, Member f (y i) := by
  apply Classical.byContradiction
  intro nz
  exact noStart D tr (initial A hq s hs y deg rel nz)

end R6.Start
