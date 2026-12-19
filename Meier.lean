import EvenFibre
namespace R6.Meier
open TensorProduct TensorSlice SerrePage MeierDifferential MeierCollapse HilbertPiece
noncomputable section
variable {k A B σ : Type} [Field k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    {w d : σ → ℕ} {f : σ → MvPolynomial σ k} {G : ℤ → Submodule k A}
    {P : (n : ℕ) → Page k n}

structure Second (B : Type) [Ring B] [Algebra k B] (G : ℤ → Submodule k A) (E : Page k 0) where
  e : B ⊗[k] A ≃ₐ[k] E.E
  vertical : ∀ b z, e z ∈ E.V b ↔ z ∈ layer B (G b)
  additive : ∀ x y, E.sign (x+y) = E.sign x + E.sign y
  parity : ∀ m : ℕ, Even m → ∀ x ∈ G m, E.sign (e (1 ⊗ₜ[k] x)) = e (1 ⊗ₜ[k] x)

variable (T : ∀ n, Passage (P n) (P (n+1))) (C : Second B G (P 0))
    (e : (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≃ₐ[k] A)
    (gr : ∀ b x, e x ∈ G b ↔ x ∈ piece w (Ideal.span (Set.range f)) b)
    (ev : ∀ i, Even (w i))

def initial : Chart B G (P 0) where
  e := C.e
  vertical := C.vertical
  even := EvenFibre.evenInduction e gr ev
    (fun x => (P 0).sign (C.e (1 ⊗ₜ[k] x)) = C.e (1 ⊗ₜ[k] x))
    (fun x y hx hy => by dsimp only at hx hy ⊢; rw [tmul_add,map_add,C.additive,hx,hy]) C.parity

variable [Fintype σ] [CharZero k] [Module.Finite k A]
    (hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
include T C e gr ev hom wp pos

theorem collapse (n : ℕ) : (P n).d = 0 :=
  MeierCollapse.collapse T (initial C e gr ev) (EvenFibre.one e gr)
    (EvenFibre.negative e gr) (EvenFibre.rigid e gr hom wp pos
      (Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective)) n

theorem everyClass (z : (P 0).E) : Permanent T z :=
  MeierCollapse.permanent T (initial C e gr ev) (EvenFibre.one e gr)
    (EvenFibre.negative e gr) (EvenFibre.rigid e gr hom wp pos
      (Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective)) z

theorem edgeSurjective {H : Type} (edge : H → A)
    (image : ∀ x : A, Permanent T (C.e (1 ⊗ₜ[k] x)) → x ∈ Set.range edge) :
    Function.Surjective edge :=
  fun x => image x (everyClass T C e gr ev hom wp pos _)
end
end R6.Meier
