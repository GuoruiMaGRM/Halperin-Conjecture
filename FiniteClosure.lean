import DualFinite
import Separating
namespace R6.FiniteClosure
open FrobeniusSplit
noncomputable section
variable {P K L S M E : Type} [CommRing P] [IsDomain P] [Field K] [Algebra P K]
    [IsFractionRing P K] [Field L] [Field S] [CommRing M] [Algebra P M]
    [Algebra.IsIntegral P M] [Algebra P L] [Algebra P S] [Algebra S L] [IsScalarTower P S L]

omit [IsDomain P] in
theorem pull (K : Type) [Field K] [Algebra P K] [IsFractionRing P K]
    [Algebra K S] [IsScalarTower P K S] [Module.Finite P (integralClosure P S)]
    (j : M →ₐ[P] L) (x : M) (nx : j x ≠ 0) {q : ℕ} (pos : 0 < q) (s : Split P q)
    (F : L →+* S) (power : ∀ a, algebraMap S L (F a) = a^q) :
    ∃ g : M →ₗ[P] P, g x ≠ 0 := by
  let C := integralClosure P S
  have mem (y : M) : F (j y) ∈ C := by
    apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom P S L) (algebraMap S L).injective).mp
    rw [IsScalarTower.toAlgHom_apply,power]
    exact ((Algebra.IsIntegral.isIntegral y).map j).pow q
  let G : M →+ C :=
    { toFun := fun y => ⟨_,mem y⟩
      map_zero' := Subtype.ext (by change F (j 0) = 0; rw [map_zero,map_zero])
      map_add' := fun a b => Subtype.ext (by change F (j (a+b)) = F (j a)+F (j b); rw [map_add,map_add]) }
  have nonzero : (G x).val ≠ 0 := fun e => nx (F.injective (e.trans (map_zero F).symm))
  obtain ⟨l,hl⟩ := Separating.onFinite K C.val.toLinearMap (G x) nonzero
  refine Separating.untwist pos s (l.toAddMonoidHom.comp G) ?_ x hl
  intro a y
  have eq : G (a • y) = a^q • G y := by
    apply Subtype.ext
    change F (j (a • y)) = a^q • F (j y)
    apply (algebraMap S L).injective
    rw [power,map_smul,Algebra.smul_def,Algebra.smul_def,map_mul,power,mul_pow,
      ← IsScalarTower.algebraMap_apply,map_pow]
  change l (G (a • y)) = _
  rw [eq,map_smul]
  rfl

omit [IsDomain P] in
theorem field (K : Type) [Field K] [Algebra P K] [IsFractionRing P K]
    [Algebra K L] [IsScalarTower P K L] [FiniteDimensional K L]
    (good : Good P) (j : M →ₐ[P] L) (x : M) (nx : j x ≠ 0) :
    ∃ g : M →ₗ[P] P, g x ≠ 0 := by
  obtain ⟨_,noeth,ufd,p,hp,s⟩ := good
  let T := separableClosure K L
  letI : Algebra P T := ((algebraMap K T).comp (algebraMap P K)).toAlgebra
  letI : IsScalarTower P K T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower P T L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap P L a = algebraMap T L (algebraMap K T (algebraMap P K a))
    rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  letI : ExpChar T p := expChar_of_injective_ringHom (f:=algebraMap P T)
    ((algebraMap K T).injective.comp (IsFractionRing.injective P K)) p
  letI := IsIntegralClosure.finite P K T (integralClosure P T)
  let n := IsPurelyInseparable.exponent T L
  exact pull K j x nx (pow_pos (expChar_pos P p) n) (s n)
    (IsPurelyInseparable.iterateFrobenius T L p le_rfl)
    (IsPurelyInseparable.algebraMap_iterateFrobenius T p le_rfl)

theorem finite (K : Type) [Field K] [Algebra P K] [IsFractionRing P K]
    (E : Type) [CommRing E] [Algebra P E] [Algebra K E] [IsScalarTower P K E]
    [FiniteDimensional K E] [IsReduced E] (good : Good P) :
    Module.Finite P (integralClosure P E) := by
  letI : IsNoetherianRing P := good.choose_spec.1
  letI := IsArtinianRing.of_finite K E
  let C := integralClosure P E
  apply DualFinite.finite K C.val.toLinearMap Subtype.val_injective
  intro x hx
  have nx : (x : E) ∉ nilradical E :=
    fun h => hx (Subtype.ext (mem_nilradical.mp h).eq_zero)
  rw [nilradical_eq_sInf,Ideal.mem_sInf] at nx
  push_neg at nx
  obtain ⟨I,hi,ni⟩ := nx
  letI : I.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal I).mp hi
  letI := Ideal.Quotient.field I
  let j := (Ideal.Quotient.mkₐ P I).comp C.val
  exact field K good j x (fun e => ni (Ideal.Quotient.eq_zero_iff_mem.mp e))
end
end R6.FiniteClosure
