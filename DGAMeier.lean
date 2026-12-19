import FibreColumn
import GradedCutoff
namespace R6.DGAMeier
open FilteredPage FilteredDGA PageOperator MultiplicativePage ProductLaws
open FibreColumn CanonicalEdge HilbertPiece
noncomputable section
variable {k C A B σ : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (G : Degrees S) (sign : EvenSign M G)
    [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    {w d : σ → ℕ} {f : σ → MvPolynomial σ k} {W : ℤ → Submodule k A}
    (H : Chart M G B W)
    (e : (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≃ₐ[k] A)
    (gr : ∀ b x, e x ∈ W b ↔ x ∈ piece w (Ideal.span (Set.range f)) b)
    (ev : ∀ i, Even (w i))
    [Fintype σ] [CharZero k] [Module.Finite k A]
    (hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)

include M G sign H e gr ev hom wp pos

theorem collapse (n : ℕ) : PageOperator.diff S (FilteredMeier.height n) = 0 :=
  FilteredMeier.collapse (P := page M G) (columns M G) (products M G)
    (second M G sign H) e gr ev hom wp pos n

theorem ontoEdge (Q : GradedCutoff.Quadrant G) : Function.Surjective (edge S) :=
  FilteredMeier.ontoEdge (P := page M G) (columns M G) (products M G)
    (second M G sign H) e gr ev hom wp pos (GradedCutoff.bounded G Q)

theorem restriction (Q : GradedCutoff.Quadrant G) (i : Coh S →ₗ[k] A)
    (comm : ∀ x, H.fibre (i x) = edge S x) : Function.Surjective i := by
  intro a
  obtain ⟨x,hx⟩ := ontoEdge M G sign H e gr ev hom wp pos Q (H.fibre a)
  exact ⟨x,H.fibre.injective ((comm x).trans hx)⟩
end
end R6.DGAMeier
