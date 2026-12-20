import Standard.AWProduct
import Standard.SingularAlgebra
import HilbertPiece
noncomputable section
namespace Standard.Singular
open Ordinary Theta MvPolynomial
variable (h : Associative) (iso : Isomorphism chain) {X : TopCat.{0}} {m n : ℕ}

include iso in
theorem chooseCycle (a : Z X m) :
    ∃ w : cycles X m, (R X m).mkQ (cyclesMap chain X m w) = (R X m).mkQ a := by
  obtain ⟨v,hv⟩ := (iso X m).2 ((R X m).mkQ a)
  obtain ⟨w,rfl⟩ := (rel X m).mkQ_surjective v
  exact ⟨w,hv⟩

theorem realize (w : cycles X m) :
    putZ (cyclesMap chain X m w) = allEquiv h iso X (atom w) := by
  exact (wholePut (cmp iso) (cls w)).symm

theorem formula (a : Z X m) (b : Z X n) :
    putZ (AW.pair a b) = times h iso X (putZ a) (putZ b) := by
  obtain ⟨u,hu⟩ := chooseCycle iso a
  obtain ⟨v,hv⟩ := chooseCycle iso b
  rw [AW.invariant _ _ _ _ hu.symm hv.symm,
    show putZ a = putZ (cyclesMap chain X m u) from congrArg (incS X m) hu.symm,
    show putZ b = putZ (cyclesMap chain X n v) from congrArg (incS X n) hv.symm,
    realize h iso u,realize h iso v]
  have e : AW.pair (cyclesMap chain X m u) (cyclesMap chain X n v) =
      cyclesMap chain X _ (pair u v) := by
    apply Subtype.ext
    exact (multiplicative X m n ⟨u.val,u.property.1⟩ ⟨v.val,v.property.1⟩).symm
  rw [e,realize h iso]
  simp only [times,LinearEquiv.symm_apply_apply]
  exact congrArg (allEquiv h iso X) (compute u v).symm

/-- Graded algebra presentation, with no condition on representatives. -/
def Presentation : Prop :=
  ∀ X : TopCat.{0}, cellular X → finiteEll X → 0 < chi X →
    letI := singRing h iso X
    letI := singAlg h iso X
    ∃ (k : ℕ) (w d : Fin k → ℕ) (f : Fin k → MvPolynomial (Fin k) ℚ),
      (∀ i, 0 < w i) ∧ (∀ i, Even (w i)) ∧ (∀ i, 0 < d i) ∧
      (∀ i, IsWeightedHomogeneous w (f i) (d i)) ∧
      ∃ e : (MvPolynomial (Fin k) ℚ ⧸ Ideal.span (Set.range f)) ≃ₐ[ℚ] AllS X,
        ∀ n : ℕ, (R6.HilbertPiece.piece w (Ideal.span (Set.range f)) n).map e.toLinearMap =
          LinearMap.range (incS X n)

theorem structureFromPresentation (law : Presentation h iso) : StructureLaw := by
  intro X cx ex hx
  letI := singRing h iso X
  letI := singAlg h iso X
  obtain ⟨k,w,d,f,hw,ev,hd,hom,e,grade⟩ := law X cx ex hx
  refine ⟨k,w,d,f,hw,ev,hd,hom,e.symm.toLinearEquiv,?_,?_⟩
  · intro i j a b z hz
    rw [show z = AW.pair a b from Subtype.ext hz,formula h iso]
    exact map_mul e.symm (putZ a) (putZ b)
  · intro n u hu
    let J := Ideal.span (Set.range f)
    have mem : Ideal.Quotient.mk J u ∈ R6.HilbertPiece.piece w J n := by
      change R6.Concrete.grade w J n _
      rw [R6.Concrete.grade,if_neg (by omega),Int.toNat_natCast]
      exact ⟨u,hu,rfl⟩
    have im : e (Ideal.Quotient.mk J u) ∈ LinearMap.range (incS X n) := by
      rw [← grade]
      exact ⟨_,mem,rfl⟩
    obtain ⟨z,hz⟩ := im
    exact ⟨z,e.symm_apply_eq.mpr hz⟩
end Standard.Singular
