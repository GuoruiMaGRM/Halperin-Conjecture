import FrobeniusSplit
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.FieldTheory.PurelyInseparable.Exponent
namespace R6.Separating
open FrobeniusSplit
noncomputable section
variable {P K L M : Type} [CommRing P] [Field K] [Algebra P K]
    [IsFractionRing P K] [Field L] [AddCommGroup M] [Module P M]

theorem descend [Module.Finite P M] (f : M →ₗ[P] K) (x : M) (nx : f x ≠ 0) :
    ∃ g : M →ₗ[P] P, g x ≠ 0 := by
  obtain ⟨n,b,hb⟩ := Module.Finite.exists_fin (R:=P) (M:=M)
  obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors P)
    (fun i => f (b i))
  let l := s.val • f
  have mem (y : M) : IsLocalization.IsInteger P (l y) := by
    have hy : y ∈ Submodule.span P (Set.range b) := hb.ge trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact hs i
    | zero => rw [map_zero]; exact IsLocalization.isInteger_zero
    | add _ _ _ _ hu hv => rw [map_add]; exact IsLocalization.isInteger_add hu hv
    | smul a _ _ hu => rw [map_smul]; exact IsLocalization.isInteger_smul hu
  choose g hg using (show ∀ y, ∃ z, algebraMap P K z = l y from mem)
  have inj := IsFractionRing.injective P K
  let G : M →ₗ[P] P :=
    { toFun := g
      map_add' := fun a b => inj (by rw [map_add,hg,hg,hg,map_add])
      map_smul' := fun a b => inj (by simp only [RingHom.id_apply,smul_eq_mul,map_mul,hg,
        map_smul,Algebra.smul_def]) }
  refine ⟨G,fun e => nx ?_⟩
  have h := hg x
  change g x = 0 at e
  rw [e,map_zero] at h
  change 0 = s.val • f x at h
  rw [Algebra.smul_def] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (IsLocalization.map_units K s).ne_zero

theorem onFinite (K : Type) [Field K] [Algebra P K] [IsFractionRing P K]
    [Algebra K L] [Algebra P L] [IsScalarTower P K L] [Module.Finite P M]
    (j : M →ₗ[P] L) (x : M) (hx : j x ≠ 0) :
    ∃ g : M →ₗ[P] P, g x ≠ 0 := by
  obtain ⟨l,hl⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective (algebraMap K L).injective)
  have h1 : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  let f := (l.restrictScalars P).comp ((LinearMap.mul P L (j x)⁻¹).comp j)
  apply descend f x
  change l ((j x)⁻¹ * j x) ≠ 0
  rw [inv_mul_cancel₀ hx,h1]
  exact one_ne_zero

theorem untwist {q : ℕ} (pos : 0 < q) (split : Split P q) (f : M →+ P)
    (hf : ∀ a : P, ∀ y : M, f (a • y) = a^q * f y) (x : M) (nx : f x ≠ 0) :
    ∃ g : M →ₗ[P] P, g x ≠ 0 := by
  obtain ⟨s,h1,h⟩ := split
  let t := f x ^ (q-1)
  let g : M →ₗ[P] P :=
    { toFun := fun y => s (f y * t)
      map_add' := fun a b => by rw [map_add,add_mul,map_add]
      map_smul' := fun a y => by rw [hf,mul_assoc,h]; rfl }
  refine ⟨g,?_⟩
  change s (f x * f x ^ (q-1)) ≠ 0
  rw [← pow_succ',Nat.sub_add_cancel pos,← mul_one (f x ^ q),h,h1,mul_one]
  exact nx
end
end R6.Separating
