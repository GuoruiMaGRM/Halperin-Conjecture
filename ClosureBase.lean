import FiniteClosure
import ParameterLocal
namespace R6.ClosureBase
open FrobeniusSplit
noncomputable section
variable {P R B E : Type} [CommRing P] [CommRing B] [CommRing R] [CommRing E]

theorem localize [Algebra P R] [Algebra R E] [Algebra P E] [IsScalarTower P R E]
    (J : Ideal P) [J.IsPrime] [Algebra (Localization.AtPrime J) R]
    [IsScalarTower P (Localization.AtPrime J) R] [Module.Finite (Localization.AtPrime J) R]
    (fin : Module.Finite P (integralClosure P E)) : Module.Finite R (integralClosure R E) := by
  let O := Localization.AtPrime J
  letI : Algebra O E := ((algebraMap R E).comp (algebraMap O R)).toAlgebra
  letI : IsScalarTower O R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower P O E := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply P R E,IsScalarTower.algebraMap_apply P O R]
    rfl
  have fg : (integralClosure P E).toSubmodule.FG := Module.Finite.iff_fg.mp fin
  obtain ⟨s,hs⟩ := fg
  have eq : Submodule.span R (s : Set E) = (integralClosure R E).toSubmodule := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      have hi : IsIntegral P x := hs.le (Submodule.subset_span hx)
      exact hi.tower_top
    · intro x hx
      have ho : IsIntegral O x := isIntegral_trans (R:=O) x (show IsIntegral R x from hx)
      obtain ⟨m,hm⟩ := ho.exists_multiple_integral_of_isLocalization J.primeCompl x
      have he : m.val • x ∈ Submodule.span P (s : Set E) := by rw [hs]; exact hm
      have h : m.val • x ∈ Submodule.span R (s : Set E) := Submodule.span_le_restrictScalars P R _ he
      rw [← IsScalarTower.algebraMap_smul R] at h
      have hu : IsUnit (algebraMap P R m.val) := by
        rw [IsScalarTower.algebraMap_apply P O R]
        exact (IsLocalization.map_units O m).map (algebraMap O R)
      obtain ⟨u,hu⟩ := hu
      rw [← hu] at h
      have ht := (Submodule.span R (s : Set E)).smul_mem (↑u⁻¹ : R) h
      rwa [← mul_smul,Units.inv_mul,one_smul] at ht
  exact Module.Finite.iff_fg.mpr (show (integralClosure R E).toSubmodule.FG from ⟨s,eq⟩)

theorem generic [IsDomain P] [IsReduced E] [Algebra P E] [Algebra P B] [Module.Finite P B] (ι : B →+* E)
    (good : Good P) (agree : ∀ p, algebraMap P E p = ι (algebraMap P B p))
    (units : ∀ s : P, s ≠ 0 → IsUnit (ι (algebraMap P B s)))
    (rep : ∀ z : E, ∃ x : B, ∃ s : P, s ≠ 0 ∧ z * ι (algebraMap P B s) = ι x) :
    Module.Finite P (integralClosure P E) := by
  let F := FractionRing P
  let g := ι.comp (algebraMap P B)
  have hg : ∀ s : nonZeroDivisors P, IsUnit (g s.val) := fun s =>
    units s.val (nonZeroDivisors.ne_zero s.property)
  letI : Algebra F E := (IsLocalization.lift (S:=F) hg).toAlgebra
  have eq (p : P) : algebraMap F E (algebraMap P F p) = ι (algebraMap P B p) :=
    IsLocalization.lift_eq hg p
  letI : IsScalarTower P F E := IsScalarTower.of_algebraMap_eq fun p => (agree p).trans (eq p).symm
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
  letI : Module.Finite F E := ⟨top ▸ (show U.FG from Submodule.fg_span (Set.finite_range _))⟩
  exact FiniteClosure.finite F E good
end
end R6.ClosureBase
