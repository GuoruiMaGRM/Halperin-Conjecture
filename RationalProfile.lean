import Meier
import Mathlib.Algebra.BigOperators.Finprod

namespace R6.RationalProfile
open HilbertPiece
noncomputable section

/-- H is total rational cohomology with its cup product. No ordinary
commutativity is imposed. pi i records rational homotopy in degree i+2. -/
structure Profile where
  H : Type
  [ring : Ring H]
  [alg : Algebra ℚ H]
  G : ℤ → Submodule ℚ H
  pi : ℕ → Type
  [add : ∀ i, AddCommGroup (pi i)]
  [module : ∀ i, Module ℚ (pi i)]

attribute [instance] Profile.ring Profile.alg Profile.add Profile.module

variable (X Y : Profile)
def FiniteType : Prop :=
  Module.Finite ℚ X.H ∧ (∀ i, Module.Finite ℚ (X.pi i)) ∧
    ∃ N, ∀ i : ℕ, N ≤ i → Subsingleton (X.pi i)

def chi : ℤ := ∑ᶠ i : ℕ, (-1 : ℤ)^i * (Module.finrank ℚ (X.G i) : ℤ)

/-- Direction of the cohomology map is from X to its cellular model Y. -/
structure Change where
  cohom : X.H ≃ₐ[ℚ] Y.H
  graded : ∀ i x, cohom x ∈ Y.G i ↔ x ∈ X.G i
  homotopy : ∀ i, Y.pi i ≃ₗ[ℚ] X.pi i

/-- Only the presentation part of the structure theorem is used. -/
structure Presentation where
  m : ℕ
  w : Fin m → ℕ
  d : Fin m → ℕ
  f : Fin m → MvPolynomial (Fin m) ℚ
  wp : ∀ i, 0 < w i
  ev : ∀ i, Even (w i)
  pos : ∀ i, 0 < d i
  hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i)
  e : (MvPolynomial (Fin m) ℚ ⧸ Ideal.span (Set.range f)) ≃ₐ[ℚ] X.H
  graded : ∀ b x, e x ∈ X.G b ↔ x ∈ piece w (Ideal.span (Set.range f)) b

variable {X Y} (c : Change X Y)

def onGrade (b : ℤ) : X.G b ≃ₗ[ℚ] Y.G b where
  toFun x := ⟨c.cohom x.val,(c.graded b _).mpr x.property⟩
  invFun y := ⟨c.cohom.symm y.val,(c.graded b _).mp (by
    rw [AlgEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (c.cohom.symm_apply_apply _)
  right_inv y := Subtype.ext (c.cohom.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' a x := Subtype.ext (map_smul _ a x.val)

include c in
theorem euler : chi X = chi Y := by
  unfold chi
  exact congrArg finsum (funext fun i => by rw [(onGrade c i).finrank_eq])

include c in
theorem finite (h : FiniteType X) : FiniteType Y := by
  obtain ⟨hc,hp,N,hN⟩ := h
  letI := hc
  refine ⟨Module.Finite.of_surjective c.cohom.toLinearEquiv.toLinearMap c.cohom.surjective,
    fun i => ?_,N,fun i hi => ?_⟩
  · letI := hp i
    exact Module.Finite.of_surjective (c.homotopy i).symm.toLinearMap (c.homotopy i).symm.surjective
  · letI := hN i hi
    exact (c.homotopy i).injective.subsingleton

def descend (p : Presentation Y) : Presentation X where
  m := p.m
  w := p.w
  d := p.d
  f := p.f
  wp := p.wp
  ev := p.ev
  pos := p.pos
  hom := p.hom
  e := p.e.trans c.cohom.symm
  graded b x := by
    rw [← c.graded b,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply,p.graded]

theorem commutes (p : Presentation X) (a b : X.H) : a*b = b*a := by
  obtain ⟨x,rfl⟩ := p.e.surjective a
  obtain ⟨y,rfl⟩ := p.e.surjective b
  rw [← map_mul,← map_mul,mul_comm]

def commRing (p : Presentation X) : CommRing X.H where
  __ := X.ring
  mul_comm := commutes p
end
end R6.RationalProfile
