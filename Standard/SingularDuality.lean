import Standard.SingularChains

noncomputable section
namespace Standard.Singular
open Module
variable {X : TopCat.{0}} {n : ℕ}

def onHomology (a : Z X n) : Dual ℚ (Homology X n) := by
  refine (relationsC X n).liftQ ((evaluate a.val).comp (cyclesC X n).subtype) ?_
  rintro _ ⟨c,rfl⟩
  apply LinearMap.mem_ker.mpr
  change evaluate a.val (boundary X n c) = 0
  rw [← adjoint,LinearMap.mem_ker.mp a.property]
  exact DFunLike.congr_fun (map_zero (evaluation X _)) c

theorem onClass (a : Z X n) (c : cyclesC X n) :
    onHomology a ((relationsC X n).mkQ c) = evaluate a.val c.val := rfl

def pairing (X : TopCat.{0}) (n : ℕ) : Z X n →ₗ[ℚ] Dual ℚ (Homology X n) where
  toFun := onHomology
  map_add' a b := by
    apply LinearMap.ext
    intro h
    obtain ⟨c,rfl⟩ := (relationsC X n).mkQ_surjective h
    exact DFunLike.congr_fun (map_add (evaluation X n) a.val b.val) c.val
  map_smul' r a := by
    apply LinearMap.ext
    intro h
    obtain ⟨c,rfl⟩ := (relationsC X n).mkQ_surjective h
    exact DFunLike.congr_fun (map_smul (evaluation X n) r a.val) c.val

theorem kernel (X : TopCat.{0}) (n : ℕ) : LinearMap.ker (pairing X n) = R X n := by
  ext a
  rw [LinearMap.mem_ker]
  change onHomology a = 0 ↔ a.val ∈ B X n
  rw [← annihilator]
  constructor
  · intro h c
    rw [← onClass a c,h,LinearMap.zero_apply]
  · intro h
    apply LinearMap.ext
    intro u
    obtain ⟨c,rfl⟩ := (relationsC X n).mkQ_surjective u
    exact h c

theorem ontoDual (X : TopCat.{0}) (n : ℕ) : Function.Surjective (pairing X n) := by
  intro L
  obtain ⟨g,hg⟩ := (L.comp (relationsC X n).mkQ).exists_extend
  obtain ⟨a,rfl⟩ := (evaluation X n).surjective g
  have agree (c : cyclesC X n) : evaluate a c.val = L ((relationsC X n).mkQ c) :=
    DFunLike.congr_fun hg c
  have closed : a ∈ Z X n := by
    apply LinearMap.mem_ker.mpr
    funext u
    rw [← onGen (d X n a) u,adjoint]
    change evaluate a (intoCycles X n (gen u)).val = _
    rw [agree]
    have e : (relationsC X n).mkQ (intoCycles X n (gen u)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    rw [e,map_zero]
    rfl
  refine ⟨⟨a,closed⟩,?_⟩
  apply LinearMap.ext
  intro u
  obtain ⟨c,rfl⟩ := (relationsC X n).mkQ_surjective u
  exact agree c

/-- Rational universal coefficients via evaluation on finite singular chains.
No finite-dimensional hypothesis on the chains or on homology is needed. -/
def duality (X : TopCat.{0}) (n : ℕ) : S X n ≃ₗ[ℚ] Dual ℚ (Homology X n) :=
  (Submodule.quotEquivOfEq _ _ (kernel X n).symm).trans
    ((pairing X n).quotKerEquivOfSurjective (ontoDual X n))

theorem finiteDegree (X : TopCat.{0}) (n : ℕ) :
    Module.Finite ℚ (S X n) ↔ Module.Finite ℚ (Homology X n) := by
  constructor
  · intro h
    letI := Module.Finite.equiv (duality X n)
    exact Module.Finite.of_injective (Dual.eval ℚ (Homology X n)) (Module.eval_apply_injective ℚ)
  · intro h
    exact Module.Finite.equiv (duality X n).symm

theorem zeroDegree (X : TopCat.{0}) (n : ℕ) :
    Subsingleton (S X n) ↔ Subsingleton (Homology X n) := by
  constructor
  · intro h
    letI := (duality X n).surjective.subsingleton
    exact (Module.eval_apply_injective ℚ (V:=Homology X n)).subsingleton
  · intro h
    exact (duality X n).injective.subsingleton

theorem finiteTotal (X : TopCat.{0}) :
    finiteFamily (S X) ↔ finiteFamily (Homology X) := by
  simp only [finiteFamily,finiteDegree,zeroDegree]

theorem equalRanks (X : TopCat.{0}) (n : ℕ) :
    finrank ℚ (S X n) = finrank ℚ (Homology X n) :=
  (duality X n).finrank_eq.trans Subspace.dual_finrank_eq

def homEuler (X : TopCat.{0}) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ)^n * (finrank ℚ (Homology X n) : ℤ)
end Standard.Singular
