import DivisionTheorem
import Mathlib.RingTheory.Localization.Basic

namespace R6.PowerTransfer
open Filter
variable {B T E : Type} [CommRing B] [CommRing T] [CommRing E]
-- N is viewed in the reduced generic fibre. Only clearing of denominators
-- and membership in the radical of tN will be used.
structure Model (B T E : Type) [CommRing B] [CommRing T] [CommRing E] (h : B) where
  incl : B →+* T
  red : T →+* E
  onto : Function.Surjective red
  nil : ∀ x, red x = 0 → IsNilpotent x
  R : Subring T
  contains : ∀ x, incl x ∈ R
  inj : Function.Injective incl
  frac : ∀ z ∈ R, ∃ x s : B, z * incl s = incl x ∧
    Function.Injective (fun y : B ⧸ Ideal.span {h} => Ideal.Quotient.mk _ s * y)
  N : Subring E
  inside : red (incl h) ∈ N
  away : ∀ x : E, ∃ n : ℕ, ∃ y ∈ R, red (incl h)^n * x = red y
  finite : ∃ (d : ℕ) (b : Fin d → E), ∀ x ∈ N, ∃ c : Fin d → T,
    (∀ j, c j ∈ R) ∧ x = ∑ j, red (c j) * b j

variable {h : B} (A : Model B T E h)
-- Contraction follows by clearing one denominator acting regularly mod h.
theorem contractFraction (ι : B →+* T) (inj : Function.Injective ι)
    (x : B) (z : T) (eq : ι x = ι h * z)
    (frac : ∃ a s : B, z * ι s = ι a ∧
      Function.Injective (fun y : B ⧸ Ideal.span {h} => Ideal.Quotient.mk _ s * y)) :
    ∃ y, x = h*y := by
  obtain ⟨a,s,ez,reg⟩ := frac
  have mul : s*x = h*a := inj (by rw [map_mul,map_mul,eq,mul_comm, mul_assoc,ez])
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply reg
  dsimp only
  rw [mul_zero,← map_mul,mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

theorem contract (x : B) (z : T) (hz : z ∈ A.R) (eq : A.incl x = A.incl h * z) :
    ∃ y, x = h*y :=
  contractFraction A.incl A.inj x z eq (A.frac z hz)

theorem clearDenominators :
    ∃ M : ℕ, ∀ x ∈ A.N, ∃ y ∈ A.R, A.red (A.incl h)^M * x = A.red y := by
  obtain ⟨d,b,hb⟩ := A.finite
  have ev : ∀ᶠ M : ℕ in atTop, ∀ i, ∃ y ∈ A.R,
      A.red (A.incl h)^M * b i = A.red y := by
    apply eventually_all.mpr
    intro i
    obtain ⟨n,y,hy,eq⟩ := A.away (b i)
    filter_upwards [eventually_ge_atTop n] with M le
    refine ⟨A.incl h^(M-n)*y,A.R.mul_mem (A.R.pow_mem (A.contains _) _) hy,?_⟩
    rw [map_mul,map_pow,← eq,← mul_assoc,← pow_add,Nat.sub_add_cancel le]
  obtain ⟨M,hM⟩ := ev.exists
  choose z hz ez using hM
  refine ⟨M,?_⟩
  intro x hx
  obtain ⟨c,hc,rfl⟩ := hb x hx
  refine ⟨∑ j, c j * z j,A.R.sum_mem (fun j _ => A.R.mul_mem (hc j) (hz j)),?_⟩
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,ez,map_mul]

def Small (c : E) : Prop :=
  c ∈ A.N ∧ ∃ n : ℕ, ∃ z ∈ A.N, c^n = A.red (A.incl h) * z

theorem powerIn (c : E) (hc : Small A c) (p : ℕ) [Fact p.Prime] :
    ∃ m : ℕ, ∃ z ∈ A.R, c^(p^m) = A.red (A.incl h * z) := by
  obtain ⟨M,cl⟩ := clearDenominators A
  obtain ⟨mem,n,u,hu,eq⟩ := hc
  let m := n*(M+1)
  have le : m ≤ p^m := Nat.le_trans (Nat.le_succ _) (Bounds.growth (Fact.out : p.Prime).two_le _)
  obtain ⟨z,hz,ez⟩ := cl (u^(M+1)*c^(p^m-m))
    (A.N.mul_mem (A.N.pow_mem hu _) (A.N.pow_mem mem _))
  refine ⟨m,z,hz,?_⟩
  calc
    c^(p^m) = c^m * c^(p^m-m) := by rw [← pow_add,Nat.add_sub_of_le le]
    _ = _ := by
      rw [show c^m = (c^n)^(M+1) from pow_mul _ _ _,eq,mul_pow,pow_succ',
        map_mul,← ez,mul_assoc,mul_assoc]

variable (p : ℕ) [Fact p.Prime] [CharP T p]

theorem eventuallyEqual (x y : T) (e : A.red x = A.red y) :
    ∀ᶠ u : ℕ in atTop, iterateFrobenius T p u x = iterateFrobenius T p u y := by
  obtain ⟨n,hn⟩ := A.nil (x-y) (by rw [map_sub,e,sub_self])
  filter_upwards [eventually_ge_atTop n] with u hu
  rw [← sub_eq_zero,← map_sub,iterateFrobenius_def]
  exact pow_eq_zero_of_le (hu.trans ((Nat.le_succ u).trans
    (Bounds.growth (Fact.out : p.Prime).two_le u))) hn

theorem eventuallySmall (x : T) (hc : Small A (A.red x)) :
    ∀ᶠ u : ℕ in atTop, ∃ z ∈ A.R, iterateFrobenius T p u x = A.incl h * z := by
  obtain ⟨m,y,hy,e⟩ := powerIn A _ hc p
  rw [← map_pow] at e
  obtain ⟨r,good⟩ := eventually_atTop.mp (eventuallyEqual A p _ _ e)
  filter_upwards [eventually_ge_atTop (m+r)] with u hu
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ u by omega)
  have v := good s (by omega)
  rw [iterateFrobenius_def,iterateFrobenius_def,← pow_mul,← pow_add,mul_pow] at v
  have pos : 0 < p^s := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨A.incl h^(p^s-1) * y^(p^s),
    A.R.mul_mem (A.R.pow_mem (A.contains _) _) (A.R.pow_mem hy _), ?_⟩
  rw [iterateFrobenius_def,v,← mul_assoc,← pow_succ',Nat.sub_add_cancel pos]

end R6.PowerTransfer
