import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

namespace R6.Nakayama
open IsLocalRing Algebra KaehlerDifferential
open scoped TensorProduct
variable {A V : Type} [CommRing A] [CommRing V] [IsLocalRing V] [Algebra A V]

-- The relative cotangent space vanishes if the closed fibre is
-- unramified and a parameter from the base generates the maximal ideal.
theorem unramified [EssFiniteType A V] [Algebra A (ResidueField V)]
    [IsScalarTower A V (ResidueField V)] [FormallyUnramified A (ResidueField V)]
    (x : A) (mx : maximalIdeal V = Ideal.span {algebraMap A V x}) :
    FormallyUnramified A V := by
  constructor
  rw [← subsingleton_tensorProduct (R := V)]
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨y,rfl⟩ := (exact_kerCotangentToTensor_mapBaseChange A V (ResidueField V)
    Ideal.Quotient.mk_surjective z).mp (Subsingleton.elim _ _)
  obtain ⟨⟨y,hy⟩,rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [kerCotangentToTensor_toCotangent]
  have h : y ∈ maximalIdeal V := (residue_eq_zero_iff y).mp hy
  rw [mx,Ideal.mem_span_singleton] at h
  obtain ⟨v,rfl⟩ := h
  have e : algebraMap V (ResidueField V) (algebraMap A V x) = 0 :=
    (residue_eq_zero_iff _).mpr (by rw [mx]; exact Ideal.mem_span_singleton_self _)
  simp only [Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,
    ← TensorProduct.smul_tmul,← Algebra.algebraMap_eq_smul_one,e,TensorProduct.zero_tmul]

variable {k : Type} [Field k] {I : Type}

theorem spanOfUnramified {B : Type} [CommRing B] [Algebra k B]
    [Algebra (MvPolynomial I k) B] [IsScalarTower k (MvPolynomial I k) B]
    [FormallyUnramified (MvPolynomial I k) B] :
    Submodule.span B (Set.range fun i : I =>
      D k B (algebraMap (MvPolynomial I k) B (MvPolynomial.X i))) = ⊤ := by
  let U := Submodule.span B (Set.range fun i : I =>
    D k B (algebraMap (MvPolynomial I k) B (MvPolynomial.X i)))
  have h (y : KaehlerDifferential k (MvPolynomial I k)) :
      KaehlerDifferential.map k k (MvPolynomial I k) B y ∈ U := by
    have mem : y ∈ Submodule.span (MvPolynomial I k) (Set.range (mvPolynomialBasis k I)) := by
      rw [Basis.span_eq]; trivial
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      have e : mvPolynomialBasis k I i = D k (MvPolynomial I k) (MvPolynomial.X i) := by
        apply (mvPolynomialBasis k I).repr.injective
        rw [Basis.repr_self,mvPolynomialBasis_repr_D_X]
      rw [e,map_D]
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact U.add_mem h₁ h₂
    | smul a _ _ ih => rw [map_smul]; exact U.smul_of_tower_mem a ih
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨y,rfl⟩ := (exact_mapBaseChange_map k (MvPolynomial I k) B z).mp (Subsingleton.elim _ _)
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact U.zero_mem
  | tmul b y => rw [mapBaseChange_tmul]; exact U.smul_mem b (h y)
  | add _ _ h₁ h₂ => rw [map_add]; exact U.add_mem h₁ h₂
end R6.Nakayama
