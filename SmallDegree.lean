import ResidueDegree
namespace R6.SmallDegree
open Polynomial ResidueDegree
noncomputable section
variable {F L A : Type} [Field F] [Field L] [CommRing A] [IsDomain A] {p e n : ℕ}

theorem separable [Algebra F L] [FiniteDimensional F L] [CharP F p]
    (lt : Module.finrank F L < p) : Algebra.IsSeparable F L := by
  constructor
  intro x
  have hx := Algebra.IsIntegral.isIntegral (R:=F) x
  apply (separable_iff_derivative_ne_zero (minpoly.irreducible hx)).mpr
  intro h
  have pos := minpoly.natDegree_pos hx
  have z := congrArg (fun q : F[X] => q.coeff ((minpoly F x).natDegree-1)) h
  simp only [coeff_derivative,← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel pos,
    (minpoly.monic hx).coeff_natDegree,one_mul,coeff_zero] at z
  exact (Nat.not_le_of_lt ((minpoly.natDegree_le (K:=F) x).trans_lt lt))
    (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff F p _).mp z))

theorem tame [CharP A p] {ρ : A →+* L} {inj : Function.Injective ρ}
    (pos : 0 < e) (bd : DegreeBound inj e n) (lt : n < p) :
    (¬ p ∣ e) ∧ LocalBasis.Separable inj := by
  letI : Algebra (FractionRing A) L := (IsFractionRing.lift (K:=FractionRing A) inj).toAlgebra
  letI : CharP (FractionRing A) p :=
    charP_of_injective_ringHom (IsFractionRing.injective A (FractionRing A)) p
  letI : Module.Finite (FractionRing A) L := bd.1
  have h : e * Module.finrank (FractionRing A) L < p := bd.2.trans_lt lt
  exact ⟨fun div => Nat.not_le_of_lt ((Nat.le_mul_of_pos_right e Module.finrank_pos).trans_lt h)
    (Nat.le_of_dvd pos div),separable ((Nat.le_mul_of_pos_left _ pos).trans_lt h)⟩
end
end R6.SmallDegree
