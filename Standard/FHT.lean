import Standard.SingularDuality
import Standard.ProductUniqueness

noncomputable section
namespace Standard.Singular
open Theta MvPolynomial

/-- FHT §32(e) uses finite total rational homology. -/
def homEll (X : TopCat.{0}) := SimplyConnectedSpace X ∧ finiteFamily (Homology X) ∧
  ∀ x : X, finiteFamily (ratPi X x)

theorem ellipticity (X : TopCat.{0}) : finiteEll X ↔ homEll X := by
  simp only [finiteEll,homEll,finiteTotal]

theorem eulerEquality (X : TopCat.{0}) : chi X = homEuler X := by
  simp only [chi,homEuler,equalRanks]

/-- FHT Proposition 32.16, first inequality. -/
def homEulerLaw : Prop := ∀ X : TopCat.{0}, cellular X → homEll X → 0 ≤ homEuler X

/-- The part of FHT Proposition 32.16 (i) → (ii) needed for collapse.
Regularity and the number of even homotopy generators are not needed. -/
def homPresentation (iso : Isomorphism chain) : Prop :=
  ∀ X : TopCat.{0}, cellular X → homEll X → 0 < homEuler X →
    letI := singRing (classAssoc iso) iso X
    letI := singAlg (classAssoc iso) iso X
    ∃ (k : ℕ) (w d : Fin k → ℕ) (f : Fin k → MvPolynomial (Fin k) ℚ),
      (∀ i, 0 < w i) ∧ (∀ i, Even (w i)) ∧ (∀ i, 0 < d i) ∧
      (∀ i, IsWeightedHomogeneous w (f i) (d i)) ∧
      ∃ e : (MvPolynomial (Fin k) ℚ ⧸ Ideal.span (Set.range f)) ≃ₐ[ℚ] AllS X,
        ∀ n : ℕ, (R6.HilbertPiece.piece w (Ideal.span (Set.range f)) n).map e.toLinearMap =
          LinearMap.range (incS X n)

theorem eulerLawIff : homEulerLaw ↔ EulerLaw := by
  simp only [homEulerLaw,EulerLaw,ellipticity,eulerEquality]

theorem presentationIff (iso : Isomorphism chain) :
    homPresentation iso ↔ Presentation (classAssoc iso) iso := by
  simp only [homPresentation,Presentation,ellipticity,eulerEquality]

/-- The actual cup product of the algebra used in homPresentation is
uniquely specified on the entire direct sum by the simplex formula. -/
theorem canonicalProduct (iso : Isomorphism chain) (X : TopCat.{0}) :
    ∃! M : AllS X →ₗ[ℚ] AllS X →ₗ[ℚ] AllS X,
      ∀ {m n} (a : Z X m) (b : Z X n), M (putZ a) (putZ b) = putZ (AW.pair a b) := by
  letI := singRing (classAssoc iso) iso X
  letI := singAlg (classAssoc iso) iso X
  refine ⟨LinearMap.mul ℚ (AllS X),?_,?_⟩
  · intro m n a b
    exact (formula (classAssoc iso) iso a b).symm
  · intro M h
    exact LinearMap.ext fun x => LinearMap.ext fun y =>
      ProductUniqueness.uniqueSingular iso M h x y
end Standard.Singular
