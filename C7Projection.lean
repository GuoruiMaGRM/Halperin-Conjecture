import C7Power
namespace R6.C7
open Polynomial FrobeniusSplit
noncomputable section
variable {A : Type} [CommRing A] {p : ℕ} [ExpChar A p]

structure Probe (A : Type) [CommRing A] (q : ℕ) where
  f : A[X] →+ A[X]
  twist : ∀ c y, f (c^q * y) = c * f y
  small : ∀ y, (f y).natDegree ≤ y.natDegree / q

def probe (n : ℕ) (l : A →+ A) (hl : ∀ a b : A, l (a^(p^n)*b) = a*l b) (r : ℕ) :
    Probe A (p^n) := by
  let q := p^n
  have pos : 0 < q := pow_pos (expChar_pos A p) n
  let t (i : ℕ) (a : A) := if i%q = r then monomial (i/q) (l a) else 0
  have z (i : ℕ) : t i 0 = 0 := by simp [t]
  let g : A[X] →+ A[X] :=
    { toFun := fun x => x.sum t
      map_zero' := by simp
      map_add' := fun x y => sum_add_index x y t z (by
        intro i a b
        by_cases hi : i%q = r <;> simp [t,hi]) }
  have gm (i : ℕ) (a : A) : g (monomial i a) = t i a := sum_monomial_index a t (z i)
  refine ⟨g,?_,?_⟩
  · intro x y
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
        unfold t
        rw [Nat.mul_comm i q,Nat.mul_add_div pos,Nat.mul_add_mod]
        split
        · rw [hl,monomial_mul_monomial]
        · rw [mul_zero]
  · intro y
    apply natDegree_sum_le_of_forall_le y.support (fun i => t i (y.coeff i))
    intro i hi
    unfold t
    split
    · exact (natDegree_monomial_le _).trans (Nat.div_le_div_right (le_natDegree_of_mem_supp _ hi))
    · simp

theorem separate (n : ℕ) (s : Split A (p^n)) (y : A[X]) (ny : y ≠ 0) :
    ∃ g : Probe A (p^n), g.f y ≠ 0 := by
  let q := p^n
  have pos : 0 < q := pow_pos (expChar_pos A p) n
  let i := y.natDegree
  let a := y.coeff i
  have na : a ≠ 0 := leadingCoeff_ne_zero.mpr ny
  obtain ⟨f,h1,h⟩ := s
  let l : A →+ A := { toFun := fun x => f (x*a^(q-1))
                      map_zero' := by simp
                      map_add' := fun x z => by rw [add_mul,map_add] }
  have hl (x b : A) : l (x^(p^n)*b) = x*l b := by
    change f (_ * a^(q-1)) = _
    rw [mul_assoc,h]; rfl
  have la : l a = a := by
    change f (a * a^(q-1)) = _
    rw [← pow_succ',Nat.sub_add_cancel pos,← mul_one (a^q),h,h1,mul_one]
  refine ⟨probe n l hl (i%q),?_⟩
  intro e
  have v := congrArg (fun z : A[X] => z.coeff (i/q)) e
  change (∑ j ∈ y.support, if j%q = i%q then monomial (j/q) (l (y.coeff j)) else 0 : A[X]).coeff (i/q) = (0 : A[X]).coeff _ at v
  rw [finset_sum_coeff,Finset.sum_eq_single i] at v
  · simp only [if_true,coeff_monomial,coeff_zero] at v
    exact na (la.symm.trans v)
  · intro j _ ne
    split
    next he =>
      have nq : j/q ≠ i/q := fun eq => ne (by
        calc
          j = j%q + q*(j/q) := (Nat.mod_add_div _ _).symm
          _ = i := by rw [eq,he,Nat.mod_add_div])
      simp [coeff_monomial,nq,Ne.symm nq]
    · simp
  · exact fun bad => (bad (mem_support_iff.mpr na)).elim
end
end R6.C7
