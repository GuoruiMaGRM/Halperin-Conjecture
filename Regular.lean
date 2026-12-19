import Coordinates
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Basis.Defs

namespace R6.Regular
open Tower Division Coordinates
open Polynomial
variable {R : Type} [CommRing R]

theorem iterMul (h x : R) (n : ℕ) :
    iter (fun y => h*y) n x = h^n*x := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, ih, pow_succ', mul_assoc]

abbrev powerIdeal (h : R) (q : ℕ) := Ideal.span ({h^q} : Set R)

noncomputable def quotientCover (h : R) (q : ℕ)
    (reg : Function.Injective (fun x => h*x)) :
    Cover (R ⧸ powerIdeal h q) (fun y => Ideal.Quotient.mk (powerIdeal h q) h * y) q where
  R := R
  mul x := h*x
  regular _ _ e := reg e
  π := Ideal.Quotient.mk _
  onto := Ideal.Quotient.mk_surjective
  equivariant x := map_mul (Ideal.Quotient.mk _) h x
  kernel x := by
    rw [Ideal.Quotient.eq_zero_iff_mem, powerIdeal, Ideal.mem_span_singleton]
    simp only [iterMul, dvd_def]

theorem annPower (h : R) (reg : Function.Injective (fun x => h*x))
    {n q : ℕ} (le : n ≤ q) (x : R ⧸ powerIdeal h q) :
    (Ideal.Quotient.mk (powerIdeal h q) h)^n * x = 0 ↔
      x ∈ Ideal.span ({(Ideal.Quotient.mk (powerIdeal h q) h)^(q-n)} :
        Set (R ⧸ powerIdeal h q)) := by
  simpa only [iterMul, Ideal.mem_span_singleton, dvd_def] using
    annQuotient (quotientCover h q reg) le x

theorem xRegular : Function.Injective (fun y : R[X] => X*y) := by
  intro x y e
  dsimp only at e
  ext i
  rw [← coeff_X_mul x i, ← coeff_X_mul y i, e]

theorem basisRegular {M J : Type} [AddCommGroup M] [Module R[X] M]
    (b : Basis J R[X] M) :
    Function.Injective (fun y : M => (X : R[X]) • y) := by
  intro x y e
  apply b.repr.injective
  dsimp only at e
  ext i : 1
  apply xRegular (R := R)
  have h := congrArg (fun z => b.repr z i) e
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using h

theorem freeRegular {B J : Type} [CommRing B] [Algebra R[X] B]
    (b : Basis J R[X] B) :
    Function.Injective (fun y : B => algebraMap R[X] B X * y) := by
  simpa only [Algebra.smul_def] using basisRegular b

theorem freeAnn {B J : Type} [CommRing B] [Algebra R[X] B]
    (b : Basis J R[X] B) {n q : ℕ} (le : n ≤ q)
    (x : B ⧸ powerIdeal (algebraMap R[X] B X) q) :
    let h := Ideal.Quotient.mk (powerIdeal (algebraMap R[X] B X) q) (algebraMap R[X] B X)
    h^n * x = 0 ↔ x ∈ Ideal.span ({h^(q-n)} : Set (B ⧸ powerIdeal (algebraMap R[X] B X) q)) :=
  annPower _ (freeRegular b) le x
end R6.Regular
