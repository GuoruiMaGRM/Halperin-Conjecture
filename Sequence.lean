import Cancellation
import Mathlib.RingTheory.Regular.RegularSequence
namespace R6.Sequence
open Cancellation RingTheory.Sequence
variable {R : Type} [CommRing R]
def Seq (J : Ideal R) : List R → Prop
  | [] => True
  | a::l => Reg J a ∧ Seq (plus J a) l

variable {J : Ideal R} {a : R} {l : List R}

theorem fromMathlib (P : List R) (h : IsWeaklyRegular R (P ++ l)) :
    Seq (Ideal.ofList P) l := by
  induction l generalizing P with
  | nil => trivial
  | cons x xs ih =>
    constructor
    · have t := h.regular_mod_prev P.length (by simp)
      have aux : ∀ (A : Ideal R), IsSMulRegular (R ⧸ (A • ⊤ : Submodule R R)) x → Reg A x := by
        intro A tx z hz
        have te : (A • ⊤ : Submodule R R) = A := Ideal.mul_top A
        rw [te] at tx
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply tx
        dsimp only
        rw [smul_zero]
        change Ideal.Quotient.mk _ (x*z) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
      apply aux
      rw [List.take_left] at t
      simpa only [List.getElem_append_right (le_refl P.length),Nat.sub_self,List.getElem_cons_zero] using t
    · have u := ih (P ++ [x]) (by simpa only [List.append_assoc,List.singleton_append] using h)
      rw [Ideal.ofList_append,Ideal.ofList_singleton] at u
      exact u

theorem liftTail (ha : Reg J a) (hl : Seq (plus J a) l) (q : ℕ) :
    Seq (plus J (a^q)) l := by
  induction l generalizing J with
  | nil => trivial
  | cons b l ih =>
    rw [Seq] at hl ⊢
    refine ⟨thicken ha hl.1 q, ?_⟩
    have h := hl.2
    unfold plus at h ⊢
    rw [sup_right_comm] at h ⊢
    exact ih (swap ha hl.1) h

theorem powers (h : Seq J l) (q : ℕ) : Seq J (l.map (fun b => b^q)) := by
  induction l generalizing J with
  | nil => trivial
  | cons b l ih =>
    rw [Seq] at h
    rw [List.map_cons,Seq]
    refine ⟨?_,ih (liftTail h.1 h.2 q)⟩
    intro x hx
    clear ih
    induction q with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ',mul_assoc] at hx
      exact ih (h.1 _ hx)

theorem push (ha : Reg J a) (hl : Seq (plus J a) l) : Reg (J ⊔ Ideal.ofList l) a := by
  induction l generalizing J with
  | nil => simpa using ha
  | cons b l ih =>
    rw [Seq] at hl
    have h := hl.2
    unfold plus at h
    rw [sup_right_comm] at h
    rw [Ideal.ofList_cons,← sup_assoc]
    exact ih (swap ha hl.1) h

theorem afterPowers (h : Seq J (a::l)) (q : ℕ) :
    Reg (J ⊔ Ideal.ofList (l.map (fun b => b^q))) a := by
  rw [Seq] at h
  exact push h.1 (powers h.2 q)

theorem regularTrunc (P : List R) (h : IsRegular R (P ++ a::l)) (q : ℕ) :
    Reg (Ideal.ofList P ⊔ Ideal.ofList (l.map (fun b => b^q))) a :=
  afterPowers (fromMathlib P h.toIsWeaklyRegular) q

end R6.Sequence
