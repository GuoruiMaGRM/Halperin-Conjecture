import Parameters
import Grading
import Sequence
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs
namespace R6.FreeStep
open Cancellation
noncomputable section
variable {A S I : Type} [CommRing A] [CommRing S] [Fintype I]
def total (φ : A →+* S) (e : I → S) (u : I → A) := ∑ i, φ (u i) * e i
def Independent (J : Ideal S) (φ : A →+* S) (e : I → S) :=
  ∀ u, total φ e u ∈ J → ∀ i, u i = 0
def Spans (J : Ideal S) (φ : A →+* S) (e : I → S) :=
  ∀ x : S, ∃ u, x - total φ e u ∈ J
def extend (φ : A →+* S) (h : S) := Polynomial.eval₂RingHom φ h
variable (φ : A →+* S) (h : S) (e : I → S)

theorem const (a : A) : extend φ h (Polynomial.C a) = φ a := Polynomial.eval₂_C _ _
theorem var : extend φ h Polynomial.X = h := Polynomial.eval₂_X _ _

theorem cons (u : I → A) (v : I → Polynomial A) :
    total (extend φ h) e (fun i => Polynomial.C (u i) + Polynomial.X * v i) =
      total φ e u + h * total (extend φ h) e v := by
  simp only [total,map_add,map_mul,const,var,add_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.mul_sum]

theorem independent [IsDomain A] {J : Ideal S} (reg : Reg J h)
    (old : Independent (plus J h) φ e) : Independent J (extend φ h) e := by
  classical
  suffices step : ∀ n : ℕ, ∀ u : I → Polynomial A, (∀ i, (u i).natDegree < n) →
      total (extend φ h) e u ∈ J → ∀ i, u i = 0 by
    intro u
    exact step ((Finset.univ.sup fun i => (u i).natDegree)+1) u
      (fun i => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (u j).natDegree) (Finset.mem_univ i)))
  intro n
  induction n with
  | zero => intro u lt _ i; exact absurd (lt i) (Nat.not_lt_zero _)
  | succ n ih =>
    intro u lt hu
    choose v hv using fun i => (show Polynomial.X ∣
      u i - Polynomial.C ((u i).coeff 0) from Polynomial.X_dvd_sub_C)
    have eq : u = fun i => Polynomial.C ((u i).coeff 0) + Polynomial.X * v i :=
      funext fun i => by rw [← hv,add_sub_cancel]
    rw [eq,cons] at hu
    have c := old (fun i => (u i).coeff 0)
      ((memPlus J h _).mpr ⟨-total (extend φ h) e v,by rw [mul_neg,sub_neg_eq_add]; exact hu⟩)
    have div (i : I) : u i = Polynomial.X * v i := by
      simpa only [c i,map_zero,sub_zero] using hv i
    have small : total (extend φ h) e v ∈ J := by
      apply reg
      have z : total φ e (fun i => (u i).coeff 0) = 0 := by simp [total,c]
      rwa [z,zero_add] at hu
    intro i
    by_cases hn : n = 0
    · by_cases hi : v i = 0
      · rw [div,hi,mul_zero]
      have l := lt i
      rw [div,Polynomial.natDegree_X_mul hi] at l
      omega
    have lv (j : I) : (v j).natDegree < n := by
      by_cases hj : v j = 0
      · rw [hj,Polynomial.natDegree_zero]; omega
      have l := lt j
      rw [div,Polynomial.natDegree_X_mul hj] at l
      omega
    rw [div,ih v lv small i,mul_zero]
end
end R6.FreeStep
