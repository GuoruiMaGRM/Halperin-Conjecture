import Canonical
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
namespace R6.ParameterLocal
open TwoStep ReducedFibre Polynomial IsLocalRing
noncomputable section
theorem finite {P B T : Type} [CommRing P] [CommRing B] [CommRing T]
    [Algebra P B] [Module.Finite P B] (ι : B →+* T) (J : Ideal P) [J.IsPrime]
    (units : ∀ s : J.primeCompl, IsUnit (ι (algebraMap P B s.val)))
    (rep : ∀ z : T, ∃ x : B, ∃ s : J.primeCompl, z * ι (algebraMap P B s.val) = ι x) :
    ∃ _ : Algebra (Localization.AtPrime J) T,
      Module.Finite (Localization.AtPrime J) T ∧
      ∀ p, algebraMap (Localization.AtPrime J) T (algebraMap P (Localization.AtPrime J) p) =
        ι (algebraMap P B p) := by
  let F := Localization.AtPrime J
  let g := ι.comp (algebraMap P B)
  have hg : ∀ s : J.primeCompl, IsUnit (g s.val) := units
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
    obtain ⟨x,s,ez⟩ := rep z
    obtain ⟨u,hu⟩ := IsLocalization.map_units F s
    have h : (u : F) • z ∈ U := by
      rw [hu,Algebra.smul_def,eq,mul_comm,ez]
      exact mem x
    have l := U.smul_mem (↑u⁻¹ : F) h
    rwa [← mul_smul,Units.inv_mul,one_smul] at l
  exact ⟨inferInstance,⟨top ▸ (show U.FG from Submodule.fg_span (Set.finite_range _))⟩,eq⟩

theorem fibre {B : Type} [CommRing B] {h : B} (D : Pair B h)
    (I : Ideal (closure D)) [I.IsPrime] :
    I.IsMaximal ↔ parameter D (closure D) ∈ I := by
  let P := Polynomial D.frame.A
  let J : Ideal P := Ideal.span {X}
  letI : J.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  let F := Localization.AtPrime J
  have mem (s : J.primeCompl) : algebraMap P B s.val ∈ D.U := by
    apply (congrArg (fun U : Submonoid B => algebraMap P B s.val ∈ U) D.frame.denominators).mpr
    exact ⟨s.val,fun e => s.property (Ideal.mem_span_singleton.mpr e),rfl⟩
  obtain ⟨alg,fin,eq⟩ := finite (P:=P) (algebraMap B D.R) J
    (fun s => IsLocalization.map_units D.R (⟨_,mem s⟩ : D.U)) (by
      intro z
      obtain ⟨⟨a,⟨s,hs⟩⟩,e⟩ := IsLocalization.surj D.U z
      rw [D.frame.denominators] at hs
      obtain ⟨p,hp,rfl⟩ := hs
      exact ⟨a,⟨p,fun h => hp (Ideal.mem_span_singleton.mp h)⟩,e⟩)
  letI : Algebra F (closure D) := ((algebraMap D.R (closure D)).comp (algebraMap F D.R)).toAlgebra
  letI : IsScalarTower F D.R (closure D) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra.IsIntegral F (closure D) := Algebra.IsIntegral.trans D.R
  let L := I.comap (algebraMap F (closure D))
  have he : parameter D (closure D) ∈ I ↔ maximalIdeal F ≤ L := by
    have hJ : maximalIdeal F = Ideal.span {algebraMap P F X} := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I:=J)]
      simp only [J,Ideal.map_span,Set.image_singleton]
      rfl
    rw [hJ,Ideal.span_singleton_le_iff_mem]
    change _ ↔ algebraMap D.R (closure D) (algebraMap F D.R (algebraMap P F X)) ∈ I
    rw [eq,← D.frame.eq]
    rfl
  rw [he]
  constructor
  · intro hi
    exact (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R:=F) I)).ge
  · intro le
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R:=F)
    have e := (maximalIdeal.isMaximal F).eq_of_le (show L ≠ ⊤ from Ideal.IsPrime.ne_top inferInstance) le
    change L.IsMaximal
    rw [← e]
    infer_instance
end
end R6.ParameterLocal
