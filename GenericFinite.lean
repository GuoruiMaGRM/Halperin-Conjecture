import Stage
namespace R6.GenericFinite
open Stage
noncomputable section
variable {P B T E : Type} [CommRing P] [IsDomain P] [CommRing B] [CommRing T] [CommRing E]

theorem artinian [Algebra P B] [Module.Finite P B] (ι : B →+* T)
    (units : ∀ s : P, s ≠ 0 → IsUnit (ι (algebraMap P B s)))
    (rep : ∀ z : T, ∃ x : B, ∃ s : P, s ≠ 0 ∧ z * ι (algebraMap P B s) = ι x) :
    IsArtinianRing T := by
  let F := FractionRing P
  let g := ι.comp (algebraMap P B)
  have hg : ∀ s : nonZeroDivisors P, IsUnit (g s.val) := fun s =>
    units s.val (nonZeroDivisors.ne_zero s.property)
  letI : Algebra F T := (IsLocalization.lift (S:=F) hg).toAlgebra
  have eq (p : P) : algebraMap F T (algebraMap P F p) = ι (algebraMap P B p) :=
    IsLocalization.lift_eq hg p
  obtain ⟨n,b,hb⟩ := Module.Finite.exists_fin (R:=P) (M:=B)
  let U := Submodule.span F (Set.range fun i => ι (b i))
  have mem (x : B) : ι x ∈ U := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P).mp
      (hb.ge (show x ∈ (⊤ : Submodule P B) from trivial))
    rw [map_sum]
    apply U.sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul,← eq,← Algebra.smul_def]
    exact U.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have top : U = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x,s,ns,ez⟩ := rep z
    have nz : algebraMap P F s ≠ 0 := (IsLocalization.map_units F
      (⟨s,mem_nonZeroDivisors_iff_ne_zero.mpr ns⟩ : nonZeroDivisors P)).ne_zero
    have h : algebraMap P F s • z ∈ U := by
      rw [Algebra.smul_def,eq,mul_comm,ez]
      exact mem x
    have l := U.smul_mem (algebraMap P F s)⁻¹ h
    rwa [inv_smul_smul₀ nz] at l
  letI : Module.Finite F T := ⟨top ▸ (show U.FG from Submodule.fg_span (Set.finite_range _))⟩
  exact IsArtinianRing.of_finite F T

theorem invertPolynomial (ψ : Polynomial P →+* T) (hx : IsUnit (ψ Polynomial.X))
    (outside : ∀ s, ¬ Polynomial.X ∣ s → IsUnit (ψ s)) (s : Polynomial P) (ns : s ≠ 0) :
    IsUnit (ψ s) := by
  induction s using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h s ih =>
    by_cases hs : Polynomial.X ∣ s
    · obtain ⟨q,rfl⟩ := hs
      have nq : q ≠ 0 := fun e => ns (by rw [e,mul_zero])
      rw [map_mul]
      exact hx.mul (ih q (show q.natDegree < (Polynomial.X*q).natDegree by
        rw [Polynomial.natDegree_X_mul nq]; exact Nat.lt_succ_self _) nq)
    exact outside _ hs

variable {h : B} (D : Rings B T E h)
include D in
theorem generic : IsArtinianRing T := by
  let F := D.frame
  let ψ := (incl D).comp (algebraMap (Polynomial F.A) B)
  have hu : IsUnit (incl D h) :=
    IsLocalization.Away.algebraMap_isUnit (S:=T) (algebraMap B D.R h)
  have ux : IsUnit (ψ Polynomial.X) := by
    change IsUnit (incl D (algebraMap (Polynomial F.A) B Polynomial.X))
    rw [← F.eq]
    exact hu
  apply artinian (P:=Polynomial F.A) (incl D)
  · apply invertPolynomial ψ ux
    intro s hs
    have mem : algebraMap (Polynomial F.A) B s ∈ D.U := by
      apply (show _ ≤ D.U from F.denominators.ge)
      exact ⟨s,hs,rfl⟩
    exact (IsLocalization.map_units D.R (⟨_,mem⟩ : D.U)).map D.R.subtype
  intro z
  obtain ⟨n,r,er⟩ := IsLocalization.Away.surj (algebraMap B D.R h) z
  obtain ⟨⟨x,s⟩,ex⟩ := IsLocalization.surj D.U r
  have ex' : (r : T) * incl D s.val = incl D x := congrArg Subtype.val ex
  change z * incl D h ^ n = (r : T) at er
  obtain ⟨s,hs⟩ := s
  rw [F.denominators] at hs
  obtain ⟨p,hp,rfl⟩ := hs
  have np : p ≠ 0 := fun e => hp (e.symm ▸ dvd_zero _)
  refine ⟨x,Polynomial.X^n*p,mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) np,?_⟩
  rw [map_mul,map_pow,← F.eq,map_mul,map_pow,← mul_assoc,er]
  exact ex'
end
end R6.GenericFinite
