import Regular
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace R6.Cancellation
open Tower
variable {R : Type} [CommRing R]
abbrev plus (J : Ideal R) (a : R) := J ⊔ Ideal.span {a}
def Reg (J : Ideal R) (a : R) : Prop := ∀ x, a*x ∈ J → x ∈ J
variable {J : Ideal R} {a b : R}
theorem memPlus (J : Ideal R) (a x : R) :
    x ∈ plus J a ↔ ∃ y, x - a*y ∈ J := by
  rw [plus, Submodule.mem_sup]
  constructor
  · rintro ⟨z,hz,t,ht,rfl⟩
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ht
    exact ⟨y,by simpa only [add_sub_cancel_right]⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,hy,a*y,Ideal.mem_span_singleton.mpr ⟨y,rfl⟩,sub_add_cancel _ _⟩

theorem swap (ra : Reg J a) (rb : Reg (plus J a) b) : Reg (plus J b) a := by
  intro x hx
  obtain ⟨y,hy⟩ := (memPlus _ _ _).mp hx
  have h : y ∈ plus J a := rb y ((memPlus _ _ _).mpr ⟨x,by simpa only [neg_sub] using J.neg_mem hy⟩)
  obtain ⟨z,hz⟩ := (memPlus _ _ _).mp h
  apply (memPlus _ _ _).mpr
  refine ⟨z,ra _ ?_⟩
  have e := J.add_mem hy (J.mul_mem_left b hz)
  rw [mul_sub b, ← add_sub_assoc, sub_add_cancel] at e
  rw [mul_sub, mul_left_comm a b]
  exact e

theorem thicken (ra : Reg J a) (rb : Reg (plus J a) b) (n : ℕ) :
    Reg (plus J (a^n)) b := by
  induction n with
  | zero =>
    intro x _
    exact (memPlus _ _ _).mpr ⟨x,by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy⟩ := (memPlus _ _ _).mp hx
    rw [pow_succ', mul_assoc] at hy
    have first := rb x ((memPlus _ _ _).mpr ⟨_,hy⟩)
    obtain ⟨z,hz⟩ := (memPlus _ _ _).mp first
    have e := J.sub_mem hy (J.mul_mem_left b hz)
    rw [mul_sub b, sub_sub_sub_cancel_left, ← mul_left_comm a b, ← mul_sub] at e
    have smaller := ih z ((memPlus _ _ _).mpr ⟨y,ra _ e⟩)
    obtain ⟨t,ht⟩ := (memPlus _ _ _).mp smaller
    apply (memPlus _ _ _).mpr
    refine ⟨t,?_⟩
    rw [pow_succ',mul_assoc]
    have v := J.add_mem hz (J.mul_mem_left a ht)
    rw [mul_sub a, ← add_sub_assoc, sub_add_cancel] at v
    exact v

theorem inject (ra : Reg J a) :
    Function.Injective (fun x : R ⧸ J => Ideal.Quotient.mk J a * x) := by
  intro x y
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [← map_mul, Ideal.Quotient.eq]
  intro e
  exact ra _ (by rwa [mul_sub])

theorem kernel {K : Ideal R} (inc : J ≤ K) (eq : K = plus J a) (x : R ⧸ J) :
    Ideal.Quotient.factor inc x = 0 ↔ ∃ y, x = Ideal.Quotient.mk J a * y := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem,eq,memPlus]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨Ideal.Quotient.mk J u, by rw [← map_mul,Ideal.Quotient.eq]; exact hu⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul,Ideal.Quotient.eq] at hv
    exact ⟨u,hv⟩

noncomputable def cover {K : Ideal R} {q : ℕ} (ra : Reg J a) (eq : K = plus J (a^q)) :
    Cover (R ⧸ K) (fun x => Ideal.Quotient.mk K a * x) q :=
  let inc : J ≤ K := eq.symm ▸ (show J ≤ plus J (a^q) from le_sup_left)
  { R := R ⧸ J
    mul := fun x => Ideal.Quotient.mk J a * x
    regular := fun _ _ e => inject ra e
    π := Ideal.Quotient.factor inc
    onto := by
      intro x
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk J z,rfl⟩
    equivariant := by intro x; rw [map_mul,Ideal.Quotient.factor_mk]
    kernel := by intro x; simp only [kernel inc eq, Regular.iterMul,map_pow] }
end R6.Cancellation
