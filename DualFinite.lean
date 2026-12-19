import Normal
namespace R6.DualFinite
noncomputable section
variable {P K M E : Type} [CommRing P] [IsDomain P] [Field K] [Algebra P K]
    [IsFractionRing P K] [AddCommGroup M] [Module P M] [AddCommGroup E]
    [Module K E] [Module P E] [IsScalarTower P K E]

theorem clear (K : Type) [Field K] [Algebra P K] [IsFractionRing P K]
    [Module K E] [IsScalarTower P K E] (j : M →ₗ[P] E) (U : Submodule P M)
    {x : E} (hx : x ∈ Submodule.span K (j '' (U : Set M))) :
    ∃ a : P, a ≠ 0 ∧ ∃ y ∈ U, j y = a • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨1,one_ne_zero,y,hy,(one_smul P _).symm⟩
  | zero => exact ⟨1,one_ne_zero,0,U.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,u,hu,eu⟩ := hx
    obtain ⟨b,hb,v,hv,ev⟩ := hy
    refine ⟨a*b,mul_ne_zero ha hb,b • u + a • v,U.add_mem (U.smul_mem _ hu) (U.smul_mem _ hv),?_⟩
    rw [map_add,map_smul,map_smul,eu,ev,smul_smul,smul_smul,mul_comm b,smul_add]
  | smul c x _ hx =>
    obtain ⟨a,ha,u,hu,eu⟩ := hx
    obtain ⟨⟨b,s⟩,e⟩ := IsLocalization.surj (nonZeroDivisors P) c
    refine ⟨s.val*a,mul_ne_zero (nonZeroDivisors.ne_zero s.property) ha,b • u,U.smul_mem _ hu,?_⟩
    rw [map_smul,eu,smul_smul,← IsScalarTower.algebraMap_smul K (b*a) x,
      ← IsScalarTower.algebraMap_smul K (s.val*a) (c • x),smul_smul,map_mul,map_mul,
      mul_comm _ c,← mul_assoc,e]

theorem finite (K : Type) [Field K] [Algebra P K] [IsFractionRing P K]
    [Module K E] [IsScalarTower P K E] [FiniteDimensional K E] [IsNoetherianRing P]
    (j : M →ₗ[P] E) (inj : Function.Injective j)
    (sep : ∀ x : M, x ≠ 0 → ∃ f : M →ₗ[P] P, f x ≠ 0) : Module.Finite P M := by
  suffices aux : ∀ W : Submodule K E, ∀ U : Submodule P M, (∀ x ∈ U, j x ∈ W) → U.FG from
    ⟨aux ⊤ ⊤ (fun _ _ => trivial)⟩
  apply IsArtinian.induction
  intro W ih U hU
  by_cases h : U = ⊥
  · rw [h]; exact Submodule.fg_bot
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨f,hf⟩ := sep x nx
  apply Submodule.fg_of_fg_map_of_fg_inf_ker f (IsNoetherian.noetherian _)
  let V := U ⊓ LinearMap.ker f
  let L := Submodule.span K (j '' (V : Set M))
  have le : L ≤ W := Submodule.span_le.mpr (by
    rintro _ ⟨y,hy,rfl⟩
    exact hU y hy.1)
  refine ih L ⟨le,?_⟩ V (fun y hy => Submodule.subset_span ⟨y,hy,rfl⟩)
  intro hw
  obtain ⟨a,ha,y,hy,ey⟩ := clear K j V (hw (hU x hx))
  have e : f y = 0 := hy.2
  rw [inj (ey.trans (j.map_smul a x).symm),map_smul,smul_eq_mul] at e
  exact mul_ne_zero ha hf e
end
end R6.DualFinite
