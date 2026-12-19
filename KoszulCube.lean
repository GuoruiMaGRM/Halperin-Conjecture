import Sequence
import Mathlib.Tactic.Ring
namespace R6.KoszulCube
variable {R : Type} [CommRing R]
abbrev Cube (R : Type) := List Bool → R
def sl (b : Bool) (x : Cube R) : Cube R := fun t => x (b::t)
def join (x y : Cube R) : Cube R
  | [] => 0
  | false::t => x t
  | true::t => y t

-- A mask marks the exterior factors. Only masks of length l.length are used.
def D : List R → Cube R → Cube R
  | [], _ => 0
  | a::l, x => join (a • sl true x + D l (sl false x)) (-D l (sl true x))

def W : ℕ → Cube R → Cube R
  | 0, x => join 0 (sl false x)
  | n+1, x => join (W n (sl false x)) (-W n (sl true x))

def InI (J : Ideal R) (l : List R) (x : Cube R) : Prop :=
  ∀ t : List Bool, t.length = l.length → x t ∈ J
def Low (l : List R) (n : ℕ) (x : Cube R) : Prop :=
  ∀ t : List Bool, t.length = l.length → t.count true < n → x t = 0

theorem linear (l : List R) (x y : Cube R) (a : R) :
    D l (x + a • y) = D l x + a • D l y := by
  induction l generalizing x y with
  | nil => simp [D]
  | cons b l ih =>
    have e (i : Bool) : sl i (x + a • y) = sl i x + a • sl i y := rfl
    funext t
    cases t with
    | nil => simp [D,join]
    | cons i t =>
      cases i <;> simp only [D,join,e,ih,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] <;> ring

theorem zero (l : List R) : D l (0 : Cube R) = 0 := by
  have e := linear l 0 0 1
  simpa using e.symm

theorem neg (l : List R) (x : Cube R) : D l (-x) = -D l x := by
  simpa [zero] using linear l 0 x (-1)

theorem sub (l : List R) (x y : Cube R) : D l (x-y) = D l x - D l y := by
  simpa [sub_eq_add_neg] using linear l x y (-1)

theorem scale (l : List R) (a : R) (x : Cube R) : D l (a • x) = a • D l x := by
  simpa [zero] using linear l 0 x a

theorem square (l : List R) (x : Cube R) : D l (D l x) = 0 := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    have ht : sl true (D (b::l) x) = -D l (sl true x) := rfl
    have hf : sl false (D (b::l) x) = D l (sl false x) + b • sl true x := add_comm _ _
    have h : D (b::l) (D (b::l) x) =
        join (b • sl true (D (b::l) x) + D l (sl false (D (b::l) x)))
          (-D l (sl true (D (b::l) x))) := rfl
    rw [h,ht,hf,neg,linear,ih,ih]
    funext t
    cases t with
    | nil => rfl
    | cons i t => cases i <;> simp [join]

theorem inside (J : Ideal R) (l : List R) (x : Cube R) (hx : InI J l x) :
    InI J l (D l x) := by
  induction l generalizing x with
  | nil => exact fun _ _ => J.zero_mem
  | cons a l ih =>
    have h (b : Bool) : InI J l (sl b x) := fun t ht => hx (b::t) (by simp [ht])
    rintro (_|⟨b,t⟩) ht
    · simp at ht
    simp only [List.length_cons,Nat.succ.injEq] at ht
    cases b
    · exact J.add_mem (J.mul_mem_left a (h true t ht)) (ih _ (h false) t ht)
    · exact J.neg_mem (ih _ (h true) t ht)

theorem raise (l : List R) (n i : ℕ) (x : Cube R) (hx : Low l n x) : Low l (n+1) (W i x) := by
  induction i generalizing l n x with
  | zero =>
    rintro (_|⟨b,t⟩) ht h
    · rfl
    cases b
    · rfl
    simp at h
    exact hx (false::t) ht (by simpa using h)
  | succ i ih =>
    rintro (_|⟨b,t⟩) ht h
    · rfl
    cases l with
    | nil => simp at ht
    | cons a l =>
      simp only [List.length_cons,Nat.succ.injEq] at ht
      cases b
      · exact ih l n (sl false x) (fun u hu he => hx (false::u) (by simp [hu]) (by simpa using he))
          t ht (by simpa using h)
      · simp at h
        have e : Low l (n-1) (sl true x) := by
          intro u hu he
          exact hx (true::u) (by simp [hu]) (by simp; omega)
        exact neg_eq_zero.mpr (ih l _ _ e t ht (by omega))
end R6.KoszulCube
