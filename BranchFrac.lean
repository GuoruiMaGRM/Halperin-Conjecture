import LengthSpan
namespace R6.BranchFrac
open TwoStep ReducedFibre Canonical
noncomputable section
variable {B : Type} [CommRing B] {h : B} (D : Pair B h) (M : MaximalSpectrum (closure D))
theorem nz {R : Type} [CommRing R] [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : IsUnit b) (n : ℕ) : a^n*b ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) hb.ne_zero

theorem fractions (y : V D M) :
    ∃ s x : B, intoV D M s ≠ 0 ∧ y * intoV D M s = intoV D M x := by
  obtain ⟨z,hz⟩ := Normal.onto D M (algebraMap (V D M) (K D M) y)
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n,r,er⟩ := IsLocalization.Away.surj (algebraMap B D.R h) t
  obtain ⟨⟨x,s⟩,ex⟩ := IsLocalization.surj D.U r
  have e : t * incl D h ^ n = (r : D.T) := er
  have e' : (r : D.T) * incl D s.val = incl D x := congrArg Subtype.val ex
  have eq : t * incl D (h^n*s.val) = incl D x := by
    rw [map_mul,map_pow,← mul_assoc,e,e']
  have u : IsUnit (intoV D M s.val) :=
    ((IsLocalization.map_units D.R s).map (algebraMap D.R (closure D))).map
      (algebraMap (closure D) (V D M))
  refine ⟨h^n*s.val,x,?_,?_⟩
  · rw [map_mul,map_pow]
    exact nz (R:=V D M) (nonzero D M) u n
  apply IsFractionRing.injective (V D M) (K D M)
  rw [map_mul,← agree,← agree,← hz,← map_mul]
  exact congrArg (projection D M) ((map_mul (red D) t _).symm.trans (congrArg (red D) eq))
end
end R6.BranchFrac
