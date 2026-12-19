import FreeTower
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
namespace R6.FrobeniusSplit
open Polynomial
noncomputable section

def Split (A : Type) [CommRing A] (q : ℕ) : Prop :=
  ∃ f : A →+ A, f 1 = 1 ∧ ∀ a b : A, f (a^q*b) = a*f b

theorem retract {k L : Type} [Field k] [Field L] (i : k →+* L) :
    ∃ f : L →+ k, f 1 = 1 ∧ ∀ a b, f (i a * b) = a * f b := by
  letI : Algebra k L := i.toAlgebra
  obtain ⟨g,hg⟩ := (Algebra.linearMap k L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective i.injective)
  refine ⟨g.toAddMonoidHom,?_,fun a b => ?_⟩
  · have h := LinearMap.congr_fun hg 1
    simpa using h
  · exact (Algebra.smul_def a b ▸ g.map_smul a b : g (algebraMap k L a * b) = a * g b)

theorem polynomial {A : Type} [CommRing A] {p : ℕ} [ExpChar A p] (n : ℕ)
    (s : Split A (p^n)) : Split A[X] (p^n) := by
  let q := p^n
  have pos : 0 < q := pow_pos (expChar_pos A p) n
  obtain ⟨f,h1,h⟩ := s
  let t (i : ℕ) (a : A) := if q ∣ i then monomial (i/q) (f a) else 0
  have z (i : ℕ) : t i 0 = 0 := by simp [t]
  let g : A[X] →+ A[X] :=
    { toFun := fun x => x.sum t
      map_zero' := by simp
      map_add' := fun x y => sum_add_index x y t z (by
        intro i a b
        by_cases hi : q ∣ i <;> simp [t,hi]) }
  have gm (i : ℕ) (a : A) : g (monomial i a) = t i a := sum_monomial_index a t (z i)
  refine ⟨g,?_,?_⟩
  · simpa [t,h1] using gm 0 1
  intro x y
  induction x using Polynomial.induction_on' with
  | add x w hx hw =>
    rw [← iterateFrobenius_def,map_add,iterateFrobenius_def,iterateFrobenius_def,
      add_mul,map_add,hx,hw,add_mul]
  | monomial i a =>
    induction y using Polynomial.induction_on' with
    | add y w hy hw => rw [mul_add,map_add,hy,hw,map_add,mul_add]
    | monomial j b =>
      rw [monomial_pow,monomial_mul_monomial,gm,gm]
      change t (i*q+j) _ = _
      have e := Nat.dvd_add_right (dvd_mul_left q i) (c:=j)
      by_cases hj : q ∣ j
      · simp only [t,e,hj,if_true,monomial_mul_monomial,h]
        rw [Nat.mul_comm i q,Nat.mul_add_div pos]
      · simp [t,e,hj]

def Good (A : Type) [CommRing A] : Prop :=
  ∃ _ : IsDomain A, IsNoetherianRing A ∧ UniqueFactorizationMonoid A ∧
    ∃ p : ℕ, ExpChar A p ∧ ∀ n : ℕ, Split A (p^n)

theorem step {A : Type} [CommRing A] (g : Good A) : Good A[X] := by
  obtain ⟨d,noeth,ufd,p,h,s⟩ := g
  exact ⟨inferInstance,inferInstance,inferInstance,p,inferInstance,fun n => polynomial (p:=p) n (s n)⟩

theorem built {k σ A : Type} [Field k] [CommRing A] {l : List (MvPolynomial σ k)}
    {φ : A →+* MvPolynomial σ k} (b : FreeTower.Built l A φ) : Good A := by
  induction b with
  | nil =>
    obtain ⟨p,hp⟩ := ExpChar.exists k
    exact ⟨inferInstance,inferInstance,inferInstance,p,hp,fun n => retract (iterateFrobenius k p n)⟩
  | cons _ _ ih => exact step ih
end
end R6.FrobeniusSplit
