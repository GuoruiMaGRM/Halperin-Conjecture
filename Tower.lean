import Division
import Bounds

namespace R6.Tower
open Division

variable {I B C D : Type} [Zero B] [Zero C] [Zero D]

def act (h : C → C) (v : I → C) : I → C := fun i => h (v i)

omit [Zero C] in
theorem evalIter (h : C → C) (v : I → C) (n : Nat) (i : I) :
    iter (act h) n v i = iter h n (v i) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg h ih

theorem commute {X Y : Type} (h : X → X) (k : Y → Y) (f : X → Y)
    (law : ∀ x, f (h x) = k (f x)) (n : Nat) (x : X) :
    f (iter h n x) = iter k n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (law _).trans (congrArg k ih)

theorem fixedZero (h : C → C) (hz : h 0 = 0) (n : Nat) : iter h n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg h ih).trans hz

-- R' maps onto C = R'/(h^q). Regularity is needed only on R'.
structure Cover (C : Type) [Zero C] (h : C → C) (q : Nat) where
  R : Type
  mul : R → R
  regular : ∀ x y, mul x = mul y → x = y
  π : R → C
  onto : ∀ c, ∃ x, π x = c
  equivariant : ∀ x, π (mul x) = h (π x)
  kernel : ∀ x, π x = 0 ↔ ∃ y, x = iter mul q y

variable {h : C → C} {q : Nat}
theorem nil (P : Cover C h q) (x : C) : iter h q x = 0 := by
  obtain ⟨y, rfl⟩ := P.onto x
  rw [← commute _ _ _ P.equivariant]
  exact (P.kernel _).mpr ⟨y,rfl⟩

theorem annihilator (P : Cover C h q) {n : Nat} (lt : n < q)
    (x : C) (e : iter h n x = 0) : ∃ y, x = h y := by
  obtain ⟨a, rfl⟩ := P.onto x
  rw [← commute _ _ _ P.equivariant] at e
  obtain ⟨b, hb⟩ := ann_image P.regular q n lt a ((P.kernel _).mp e)
  exact ⟨P.π b, (congrArg P.π hb).trans (P.equivariant b)⟩

-- t acts by shifting coefficients in a polynomial variable, even over
-- a coefficient ring with zero divisors. J indexes a free basis.
theorem regularByCoefficients {R J A : Type} (t : R → R) (c : R → J → Nat → A)
    (ext : ∀ x y, (∀ j n, c x j n = c y j n) → x = y)
    (shift : ∀ x j n, c (t x) j (n+1) = c x j n) :
    ∀ x y, t x = t y → x = y := by
  intro x y e
  apply ext
  intro j n
  rw [← shift x j n, ← shift y j n, e]

-- Projecting a preimage to the desired homogeneous component.
omit [Zero C] in
theorem projectIter (proj : Int → C → C) (d : Int)
    (law : ∀ a x, proj a (h x) = h (proj (a-d) x))
    (n : Nat) (a : Int) (x : C) :
    proj a (iter h n x) = iter h n (proj (a - (n : Int)*d) x) := by
  induction n generalizing a with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, law, ih, iter, Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [show a - d - (n : Int)*d = a - ((n : Int)*d + d) by omega]

structure Stage (I : Type) where
  B : Type
  C : Type
  [zb : Zero B]
  [zc : Zero C]
  φ : B → C
  φzero : φ 0 = 0
  grade : Int → B → Prop
  proj : Int → C → C
  idem : ∀ a x, proj a (proj a x) = proj a x
  lift : ∀ a x, proj a x = x → ∃ y, grade a y ∧ φ y = x
  eqn : I → (I → C) → C
  G : Type
  row : G → (I → B) → B

attribute [instance] Stage.zb Stage.zc

-- Use a full homogeneous lift as witness. Only its low coordinates
-- enter the old radical rows. No uniqueness in high degree is implied.
def Good (S : Stage I) (w : I → Int) (q : Nat) : Prop :=
  ∃ (ρ : Int) (v : I → S.C) (u : I → S.B),
    0 < ρ ∧ (¬ ∀ i, v i = 0) ∧
    (∀ i, S.proj ((q : Int)*w i-ρ) (v i) = v i) ∧
    (∀ i, S.grade ((q : Int)*w i-ρ) (u i)) ∧
    (∀ i, S.φ (u i) = v i) ∧ (∀ i, S.eqn i v = 0) ∧
    (∀ g, S.row g u = 0)

structure Step (S T : Stage I) (w : I → Int) (q : Nat) where
  d : Int
  pos : 0 < d
  index : I
  h : S.C → S.C
  k : S.B → S.B
  cover : Cover S.C h q
  reg : ∀ x y, k x = k y → x = y
  kz : k 0 = 0
  compat : ∀ x, S.φ (k x) = h (S.φ x)
  graded : ∀ a x, S.grade a x → S.grade (a+d) (k x)
  project : ∀ a x, S.proj a (h x) = h (S.proj (a-d) x)
  low : ∀ a, a < (q : Int)*d → ∀ x y, S.grade a x → S.grade a y →
    S.φ x = S.φ y → x = y
  zeroGrade : ∀ a, S.grade a 0
  red : S.C → T.C
  tau : S.B → T.B
  square : ∀ x, T.φ (tau x) = red (S.φ x)
  ker : ∀ x, red x = 0 ↔ ∃ y, x = h y
  redProj : ∀ a x, T.proj a (red x) = red (S.proj a x)
  tauGrade : ∀ a x, S.grade a x → T.grade a (tau x)
  eqMul : ∀ i v, S.eqn i (act h v) = h (S.eqn i v)
  eqRed : ∀ i v, T.eqn i (fun j => red (v j)) = red (S.eqn i v)
  oldMul : ∀ g u, S.row g (act k u) = k (S.row g u)
  support : ∀ g u v, (∀ i, w i ≤ d → u i = v i) → S.row g u = S.row g v
  nextEq : (I → S.B) → S.B
  eqGrade : ∀ ρ u, (∀ i, S.grade ((q : Int)*w i-ρ) (u i)) →
    S.grade ((q : Int)*d-ρ) (nextEq u)
  eqPhi : ∀ u, S.φ (nextEq u) = S.eqn index (fun i => S.φ (u i))
  eqK : ∀ u, nextEq (act k u) = k (nextEq u)
  nextRow : T.G → (I → S.B) → S.B
  rowTau : ∀ g u, T.row g (fun i => tau (u i)) = tau (nextRow g u)
  tauKill : ∀ x, tau (k x) = 0

variable {S T : Stage I} {w : I → Int}

def Transfer (L : Step S T w q) : Prop :=
  ∀ u, L.nextEq u = 0 → (∀ g, S.row g u = 0) →
    ∀ g, ∃ b, L.nextRow g u = L.k b

theorem gradeIter (L : Step S T w q) (n : Nat) (a : Int) (x : S.B)
    (hg : S.grade (a - (n : Int)*L.d) x) : S.grade a (iter L.k n x) := by
  induction n generalizing a with
  | zero => simpa [iter] using hg
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul,
      show a - ((n : Int)*L.d + L.d) = a - L.d - (n : Int)*L.d by omega] at hg
    have z := L.graded _ _ (ih (a-L.d) hg)
    rw [Int.sub_add_cancel] at z
    exact z

theorem maxPower {X : Type} (H : X → X) (v : X) (q : Nat)
    (stop : ¬ ∃ y, v = iter H q y) :
    ∃ n, n < q ∧ (∃ y, v = iter H n y) ∧ ¬ ∃ z, v = iter H (n+1) z := by
  induction q with
  | zero => exact False.elim (stop ⟨v,rfl⟩)
  | succ q ih =>
    by_cases hq : ∃ y, v = iter H q y
    · exact ⟨q,Nat.lt_succ_self _,hq,stop⟩
    · obtain ⟨n,lt,rest⟩ := ih hq
      exact ⟨n,Nat.lt_succ_of_lt lt,rest⟩

theorem gradedPrimitive (L : Step S T w q) (ρ : Int) (v : I → S.C)
    (nz : ¬ ∀ i, v i = 0)
    (hom : ∀ i, S.proj ((q : Int)*w i-ρ) (v i) = v i) :
    ∃ n, n < q ∧ ∃ y : I → S.C, v = iter (act L.h) n y ∧
      (¬ ∀ i, L.red (y i) = 0) ∧
      ∀ i, S.proj ((q : Int)*w i-(ρ+(n : Int)*L.d)) (y i) = y i := by
  have stop : ¬ ∃ y, v = iter (act L.h) q y := by
    rintro ⟨y,e⟩
    apply nz
    intro i
    rw [e, evalIter, nil L.cover]
  obtain ⟨n,lt,⟨x,e⟩,hx⟩ := maxPower (act L.h) v q stop
  let y := fun i => S.proj ((q : Int)*w i-(ρ+(n : Int)*L.d)) (x i)
  have fac : v = iter (act L.h) n y := by
    funext i
    have hi := hom i
    rw [e, evalIter, projectIter _ _ L.project] at hi
    rw [evalIter, e, evalIter]
    unfold y
    rw [← Int.sub_sub]
    exact hi.symm
  refine ⟨n, lt, y, fac, ?_, ?_⟩
  · intro zero
    have hz := fun i => (L.ker _).mp (zero i)
    let z := fun i => Classical.choose (hz i)
    have yz : y = act L.h z := funext fun i => Classical.choose_spec (hz i)
    have plus : v = iter (act L.h) (n+1) z := by
      rw [fac, yz, Nat.add_comm n 1, join]
      rfl
    exact hx ⟨z,plus⟩
  · intro i
    exact S.idem _ _

theorem firstInvariant (L : Step S T w q) {n : Nat} (lt : n < q)
    (y : I → S.C) (eq : ∀ i, S.eqn i (iter (act L.h) n y) = 0) :
    ∀ i, T.eqn i (fun j => L.red (y j)) = 0 := by
  intro i
  rw [L.eqRed, L.ker]
  apply annihilator L.cover lt
  exact (commute _ _ _ (L.eqMul i) n y).symm.trans (eq i)

theorem secondInvariant (L : Step S T w q) (tr : Transfer L)
    (ρ : Int) (pos : 0 < ρ) (n : Nat) (u z : I → S.B)
    (gu : ∀ i, S.grade ((q : Int)*w i-ρ) (u i))
    (gz : ∀ i, S.grade ((q : Int)*w i-(ρ+(n : Int)*L.d)) (z i))
    (same : ∀ i, S.φ (u i) = iter L.h n (S.φ (z i)))
    (eq : S.eqn L.index (fun i => S.φ (u i)) = 0)
    (old : ∀ g, S.row g u = 0) :
    ∀ g, T.row g (fun i => L.tau (z i)) = 0 := by
  have qpos : 0 ≤ (q : Int) := by omega
  have agree : ∀ i, w i ≤ L.d → u i = iter (act L.k) n z i := by
    intro i hi
    rw [evalIter]
    apply L.low _ (Bounds.low _ _ _ _ qpos hi pos) _ _ (gu i)
    · apply gradeIter
      rw [Int.sub_sub]
      exact gz i
    · exact (same i).trans (commute _ _ _ L.compat n _).symm
  have newEq : L.nextEq (iter (act L.k) n z) = 0 := by
    apply L.low _ (Int.sub_lt_self _ pos) _ _ _ (L.zeroGrade _)
    · rw [L.eqPhi, S.φzero]
      have same' : (fun i => S.φ (iter (act L.k) n z i)) = fun i => S.φ (u i) := by
        funext i
        rw [evalIter, commute _ _ _ L.compat, same]
      rw [same']
      exact eq
    · apply L.eqGrade
      intro i
      rw [evalIter]
      apply gradeIter
      rw [Int.sub_sub]
      exact gz i
  have a : L.nextEq z = 0 := by
    apply cancel L.reg n
    rw [← commute _ _ _ L.eqK, newEq, fixedZero _ L.kz]
  have b : ∀ g, S.row g z = 0 := by
    intro g
    apply cancel L.reg n
    rw [← commute _ _ _ (L.oldMul g), ← L.support g _ _ agree, old, fixedZero _ L.kz]
  intro g
  obtain ⟨b', eb⟩ := tr z a b g
  rw [L.rowTau, eb, L.tauKill]

theorem advance (L : Step S T w q) (tr : Transfer L) (good : Good S w q) :
    Good T w q := by
  obtain ⟨ρ,v,u,pos,nz,hom,gu,uv,eq,old⟩ := good
  obtain ⟨n,lt,y,fac,ny,hy⟩ := gradedPrimitive L ρ v nz hom
  let r := ρ+(n : Int)*L.d
  have rp : 0 < r := Int.add_pos_of_pos_of_nonneg pos
    (Int.mul_nonneg (by omega) (Int.le_of_lt L.pos))
  have lifts := fun i => S.lift _ _ (hy i)
  let z := fun i => Classical.choose (lifts i)
  have gz : ∀ i, S.grade ((q : Int)*w i-r) (z i) :=
    fun i => (Classical.choose_spec (lifts i)).1
  have zy : ∀ i, S.φ (z i) = y i := fun i => (Classical.choose_spec (lifts i)).2
  refine ⟨r,fun i => L.red (y i),fun i => L.tau (z i),rp,ny,?_,
    fun i => L.tauGrade _ _ (gz i),?_,?_,?_⟩
  · intro i
    exact (L.redProj _ _).trans (congrArg L.red (hy i))
  · intro i
    exact (L.square _).trans (congrArg L.red (zy i))
  · apply firstInvariant L lt
    rw [← fac]
    exact eq
  · apply secondInvariant L tr ρ pos n u z gu gz _ _ old
    · intro i
      rw [zy, uv, fac, evalIter]
    · rw [show (fun i => S.φ (u i)) = v from funext uv]
      exact eq _

-- The terminal rows are coordinate projections.
theorem terminal (last : ∀ i : I, ∃ g, ∀ u, S.row g u = u i) :
    ¬ Good S w q := by
  rintro ⟨_,v,u,_,nz,_,_,uv,_,old⟩
  apply nz
  intro i
  obtain ⟨g,hg⟩ := last i
  rw [← uv, ← hg u, old, S.φzero]

-- A length-N chain. No transfer or transition is required beyond its end.
structure Chain (I : Type) (w : I → Int) (q N : Nat) where
  stage : Nat → Stage I
  step : ∀ j, j < N → Step (stage j) (stage (j+1)) w q
  last : ∀ i : I, ∃ g, ∀ u, (stage N).row g u = u i

theorem noStart {N : Nat} (F : Chain I w q N)
    (tr : ∀ j hj, Transfer (F.step j hj)) : ¬ Good (F.stage 0) w q := by
  intro start
  have go : ∀ j, j ≤ N → Good (F.stage j) w q := by
    intro j
    induction j with
    | zero => exact fun _ => start
    | succ j ih =>
      intro hj
      exact advance (F.step j hj) (tr j hj) (ih (Nat.le_of_succ_le hj))
  exact terminal F.last (go N (Nat.le_refl N))

end R6.Tower
