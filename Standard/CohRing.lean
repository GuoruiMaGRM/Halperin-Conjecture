import Standard.Ordinary
noncomputable section
namespace Standard
namespace Ordinary
open Shuffle
variable {X : TopCat.{0}} {m n k : ℕ}

theorem full (u : Cube X n) (e : unitInterval) (h : (Finset.univ : Finset (Fin n)).card = n) :
    u.comp (side Finset.univ h e) = u := by
  ext t
  change u _ = u t
  apply congrArg u
  funext i
  simp only [side,ContinuousMap.coe_mk,dif_pos (Finset.mem_univ i)]
  apply congrArg t
  apply Fin.ext
  rw [rank]
  rw [cut,show (Finset.univ.filter (· < i)) = Finset.Iio i by ext j; simp,Fin.card_Iio]

theorem evFull (a : Raw X n) (u : Cube X n) (e : unitInterval) :
    ev a u Finset.univ e = a u := by
  have h : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [ev,dif_pos h,full]

theorem evUnit (u : Cube X n) (e : unitInterval) :
    ev (constant X 1).val u ∅ e = 1 := by
  rw [ev,dif_pos Finset.card_empty]
  rfl

theorem lUnit (a : Raw X n) : prodAt (constant X 1).val a n = a := by
  funext u
  unfold prodAt Shuffle.star
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
  · rw [term,evUnit,Finset.compl_empty,evFull]
    simp [crossings]
  · intro t _ ht
    have z : t.card ≠ 0 := mt Finset.card_eq_zero.mp ht
    rw [term,ev,dif_neg z,mul_zero,zero_mul]

theorem rUnit (a : Raw X n) : prodAt a (constant X 1).val n = a := by
  funext u
  unfold prodAt Shuffle.star
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [term,evFull,Finset.compl_univ,evUnit]
    simp [crossings]
  · intro t _ ht
    have z : tᶜ.card ≠ 0 := by simpa using ht
    simp only [term,ev,dif_neg z,mul_zero]

def CochainAssociative : Prop :=
  ∀ (X : TopCat.{0}) (m n k : ℕ) (a : normalized X m) (b : normalized X n)
    (c : normalized X k), prodAt (cup a.val b.val) c.val (m+n+k) =
      prodAt a.val (cup b.val c.val) (m+n+k)

theorem same (a : cycles X m) (b : cycles X n) (e : m = n)
    (v : ℕ → (i : ℕ) → Raw X i) (ha : a.val = v 0 m) (hb : b.val = v 0 n) :
    atom a = atom b := by
  subst n
  rw [show a = b from Subtype.ext (ha.trans hb.symm)]

/-- Only associativity on homogeneous cohomology classes is needed. -/
def Associative : Prop :=
  ∀ (X : TopCat.{0}) (m n k : ℕ) (a : cycles X m) (b : cycles X n) (c : cycles X k),
    atom (pair (pair a b) c) = atom (pair a (pair b c))

theorem ofCochain (h : CochainAssociative) : Associative := by
  intro X m n k a b c
  apply same _ _ (Nat.add_assoc m n k) (fun _ => prodAt a.val (cup b.val c.val))
  · rw [← h X m n k ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩ ⟨c.val,c.property.1⟩,prodCup]
    rfl
  · rw [prodCup]; rfl

theorem assoc (h : Associative) (u v w : SumH X) :
    timesH X (timesH X u v) w = timesH X u (timesH X v w) := by
  induction u using atoms with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | pure m a =>
    induction v using atoms with
    | zero => simp
    | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
    | pure n b =>
      induction w using atoms with
      | zero => simp
      | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
      | pure k c =>
        rw [compute,compute,compute,compute]
        exact h X m n k a b c

theorem left (u : SumH X) : timesH X (atom (constant X 1)) u = u := by
  induction u using atoms with
  | zero => simp
  | add a b ha hb => rw [map_add,ha,hb]
  | pure n a =>
    rw [compute]
    apply same _ _ (Nat.zero_add n) (fun _ => prodAt (constant X 1).val a.val)
    · rw [prodCup]; rfl
    · exact (lUnit _).symm

theorem right (u : SumH X) : timesH X u (atom (constant X 1)) = u := by
  induction u using atoms with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | pure n a =>
    rw [compute]
    apply congrArg atom
    apply Subtype.ext
    exact (prodCup a.val (constant X 1).val).symm.trans (rUnit a.val)

def ring (X : TopCat.{0}) (h : Associative) : Ring (SumH X) where
  __ := inferInstanceAs (AddCommGroup (SumH X))
  mul := fun a b => timesH X a b
  one := atom (constant X 1)
  mul_assoc := assoc h
  one_mul := left
  mul_one := right
  left_distrib := fun a b c => map_add (timesH X a) b c
  right_distrib := fun a b c => DFunLike.congr_fun (map_add (timesH X) a b) c
  zero_mul := fun c => DFunLike.congr_fun (map_zero (timesH X)) c
  mul_zero := fun a => map_zero (timesH X a)

def total (h : Associative) (X : TopCat.{0}) : Total X := by
  letI := ring X h
  letI : Algebra ℚ (SumH X) := Algebra.ofModule
    (fun a x y => DFunLike.congr_fun (map_smul (timesH X) a x) y)
    (fun a x y => map_smul (timesH X x) a y)
  exact { A := SumH X
          inc := put X
          pr := pr X
          left := by intros; simp [pr,put]
          off := by intro n m h x; simp [pr,put,DirectSum.component.of,h.symm]
          expansion := expansion
          unit := rfl
          product := fun _ _ a b => ⟨pair a b,rfl,(compute a b).symm⟩ }
end Ordinary
end Standard
