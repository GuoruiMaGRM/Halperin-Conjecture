import FirstModel
import VertexEdge
import DGAMeier
namespace R6.CochainMeier
open FilteredPage FilteredDGA PageOperator MultiplicativePage ScalarRows
open FibreColumn CanonicalEdge HilbertPiece
noncomputable section
variable {k C A B σ : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    {M : Model S} {G : Degrees S} (sign : EvenSign M G)
    [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    {w d : σ → ℕ} {f : σ → MvPolynomial σ k} {W : ℤ → Submodule k A}
    {R : Rows k} (T : Base R B) (J : Connected R)
    (D : FirstModel.Model M G R W)
    (e : (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≃ₐ[k] A)
    (gr : ∀ b x, e x ∈ W b ↔ x ∈ piece w (Ideal.span (Set.range f)) b)
    (ev : ∀ i, Even (w i))
    [Fintype σ] [CharZero k] [Module.Finite k A]
    (hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)

def second : Chart M G B W := FirstModel.chart (Module.finBasis k A) D T J

def atVertex (t : R.X 0) (z : LinearMap.ker S.D) : A :=
  (D.L 0).symm (FilteredPassage.toK S 1 0 (closed S z)).val t

def restriction : Coh S →ₗ[k] A :=
  VertexEdge.restrict (FirstModel.first (Module.finBasis k A) D) J

omit [CharZero k] in
theorem evaluation (t : R.X 0) (z : LinearMap.ker S.D) :
    atVertex D t z = restriction J D ((exacts S).mkQ z) :=
  VertexEdge.evaluate (FirstModel.first (Module.finBasis k A) D) J z t

include sign T J D e gr ev hom wp pos

theorem collapse (n : ℕ) : diff S (FilteredMeier.height n) = 0 :=
  DGAMeier.collapse M G sign (second T J D) e gr ev hom wp pos n

theorem ontoEdge (Q : GradedCutoff.Quadrant G) : Function.Surjective (edge S) :=
  DGAMeier.ontoEdge M G sign (second T J D) e gr ev hom wp pos Q

theorem ontoVertex (Q : GradedCutoff.Quadrant G) : Function.Surjective (restriction J D) :=
  (second T J D).fibre.symm.surjective.comp (ontoEdge sign T J D e gr ev hom wp pos Q)

theorem fibreRestriction (Q : GradedCutoff.Quadrant G) (t : R.X 0) (i : Coh S →ₗ[k] A)
    (h : ∀ z, i ((exacts S).mkQ z) = atVertex D t z) :
    Function.Surjective i := by
  have eq : i = restriction J D :=
    VertexEdge.identifies (FirstModel.first (Module.finBasis k A) D) J t i h
  rw [eq]
  exact ontoVertex sign T J D e gr ev hom wp pos Q
end
end R6.CochainMeier
