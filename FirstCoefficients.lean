import ScalarRows
import FibreColumn
namespace R6.FirstCoefficients
open TensorProduct ScalarRows ConstantCup FilteredPage FilteredPassage
noncomputable section
variable {k C A I : Type} [Field k] [Ring C] [Algebra k C] [CommRing A] [Algebra k A]
    [Fintype I] [DecidableEq I] {S : Data k C} {R : Rows k} {e : Basis I k A}

structure First (S : Data k C) (R : Rows k) (e : Basis I k A) where
  L : ∀ p, (R.X p → A) ≃ₗ[k] E S 1 p
  out : ∀ p x, outD S 1 p (L p x) = L (p+1) (extend e (R.b p) x)
  prev : ∀ p x, inD S 1 p (L (p-1) x) = L p (extend e (R.a p) x)

variable (F : First S R e) (p : ℤ)
abbrev cycles (R : Rows k) (e : Basis I k A) (p : ℤ) := LinearMap.ker (extend e (R.b p))
abbrev bd (R : Rows k) (e : Basis I k A) (p : ℤ) :=
  ConstantCohomology.boundaries (extend e (R.a p)) (extend e (R.b p))

def lift : cycles R e p →ₗ[k] K S 1 p :=
  ((F.L p).toLinearMap.comp (cycles R e p).subtype).codRestrict _ fun x => by
    change outD S 1 p (F.L p x.val) = 0
    rw [F.out,LinearMap.mem_ker.mp x.property,map_zero]

omit [DecidableEq I] in
theorem surjLift : Function.Surjective (lift F p) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := (F.L p).surjective y
  rw [LinearMap.mem_ker,F.out] at hy
  exact ⟨⟨x,LinearMap.mem_ker.mpr ((F.L (p+1)).injective (hy.trans (map_zero _).symm))⟩,rfl⟩

def send := (passage S 1 p).comp (lift F p)

omit [DecidableEq I] in
theorem kernel : LinearMap.ker (send F p) = bd R e p := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker,send,LinearMap.comp_apply,boundary]
  change (∃ y, inD S 1 p y = F.L p x.val) ↔ ∃ z, extend e (R.a p) z = x.val
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨z,rfl⟩ := (F.L (p-1)).surjective y
    exact ⟨z,(F.L p).injective ((F.prev p z).symm.trans h)⟩
  · rintro ⟨z,h⟩
    exact ⟨_,(F.prev p z).trans (congrArg (F.L p) h)⟩

def descend : (cycles R e p ⧸ bd R e p) ≃ₗ[k] E S 2 p :=
  (Submodule.quotEquivOfEq _ _ (kernel F p).symm).trans
    ((send F p).quotKerEquivOfSurjective ((surj S 1 p).comp (surjLift F p)))

def column : HH R p ⊗[k] A ≃ₗ[k] E S 2 p :=
  (ConstantCup.iso e (R.a p) (R.b p)).symm.trans (descend F p)

def pureCycle (x : ScalarRows.Z R p) (v : A) :=
  lift F p (ConstantCup.cycle e (R.b p) x v)

theorem compute (x : ScalarRows.Z R p) (v : A) :
    column F p (cls R p x ⊗ₜ[k] v) = passage S 1 p (pureCycle F p x v) := by
  rw [column,LinearEquiv.trans_apply,← ConstantCup.pure e (R.a p) (R.b p) x v,
    LinearEquiv.symm_apply_apply]
  rfl
end
end R6.FirstCoefficients
