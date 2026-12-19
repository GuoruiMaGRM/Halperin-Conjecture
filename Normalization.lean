import ClosureBase
import StageChoice
import Valuation
namespace R6.Normalization
open TwoStep ReducedFibre Canonical Polynomial FrobeniusSplit
noncomputable section
variable {B : Type} [CommRing B] {h : B} (D : Pair B h)

theorem finite (good : Good D.frame.A) : Module.Finite D.R (closure D) := by
  let P := Polynomial D.frame.A
  let J : Ideal P := Ideal.span {X}
  letI : J.IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  let F := Localization.AtPrime J
  have mem (s : J.primeCompl) : algebraMap P B s.val ∈ D.U := by
    apply (congrArg (fun U : Submonoid B => algebraMap P B s.val ∈ U) D.frame.denominators).mpr
    exact ⟨s.val,fun e => s.property (Ideal.mem_span_singleton.mpr e),rfl⟩
  obtain ⟨alg,fin,eq⟩ := ParameterLocal.finite (P:=P) (algebraMap B D.R) J
    (fun s => IsLocalization.map_units D.R (⟨_,mem s⟩ : D.U)) (by
      intro z
      obtain ⟨⟨a,⟨s,hs⟩⟩,e⟩ := IsLocalization.surj D.U z
      rw [D.frame.denominators] at hs
      obtain ⟨p,hp,rfl⟩ := hs
      exact ⟨a,⟨p,fun h => hp (Ideal.mem_span_singleton.mp h)⟩,e⟩)
  letI : Algebra P D.R := ((algebraMap B D.R).comp (algebraMap P B)).toAlgebra
  letI : Algebra P D.E := ((algebraMap D.R D.E).comp (algebraMap P D.R)).toAlgebra
  letI : IsScalarTower P F D.R := IsScalarTower.of_algebraMap_eq fun a => (eq a).symm
  letI : IsScalarTower P D.R D.E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := TwoStep.reduced D
  apply ClosureBase.localize J
  apply ClosureBase.generic (P:=P) (intoE D) (step good) (fun _ => rfl)
  · let ψ := (intoE D).comp (algebraMap P B)
    have ux : IsUnit (ψ X) := by
      change IsUnit (intoE D (algebraMap P B X))
      rw [← D.frame.eq]
      exact ReducedFibre.unit D
    apply GenericFinite.invertPolynomial ψ ux
    intro a ha
    have hm := mem ⟨a,fun e => ha (Ideal.mem_span_singleton.mp e)⟩
    exact (IsLocalization.map_units D.R (⟨_,hm⟩ : D.U)).map (algebraMap D.R D.E)
  intro z
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n,r,er⟩ := IsLocalization.Away.surj (algebraMap B D.R h) y
  obtain ⟨⟨x,⟨s,hs⟩⟩,ex⟩ := IsLocalization.surj D.U r
  rw [D.frame.denominators] at hs
  obtain ⟨a,ha,rfl⟩ := hs
  have na : a ≠ 0 := fun e => ha (e.symm ▸ dvd_zero _)
  refine ⟨x,X^n*a,mul_ne_zero (pow_ne_zero _ X_ne_zero) na,?_⟩
  have e : y * incl D h ^ n = (r : D.T) := er
  have e' : (r : D.T) * incl D (algebraMap P B a) = incl D x := congrArg Subtype.val ex
  rw [map_mul,map_pow,← D.frame.eq,map_mul,map_pow,← mul_assoc]
  have v := congrArg (red D) ((congrArg (fun w => w * incl D (algebraMap P B a)) e).trans e')
  simp only [map_mul,map_pow] at v
  exact v

theorem stage {k σ : Type} [Field k] {P l : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
    {d : Pair (MvPolynomial σ k ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a)}
    (tail : StageChoice.FromTail P a l d) : Module.Finite d.R (closure d) := by
  obtain ⟨φ,b,_⟩ := tail
  exact finite d (built b)

section
variable {k σ : Type} [Field k] [Fintype σ] {P l : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
    {d : Pair (MvPolynomial σ k ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a)}
    (tail : StageChoice.FromTail P a l d) (M : MaximalSpectrum (closure d))

include tail in
theorem dvr : IsDiscreteValuationRing (V d M) := by
  letI := stage tail
  exact Valuation.dvr d M

def index : ℕ :=
  letI := stage tail
  Valuation.index d M

theorem positive : 0 < index tail M := by
  letI := stage tail
  exact Valuation.index_pos d M

theorem ramification :
    ∃ π v : V d M, IsLocalRing.maximalIdeal (V d M) = Ideal.span {π} ∧
      IsUnit v ∧ intoV d M (Ideal.Quotient.mk _ a) = π^(index tail M)*v := by
  letI := stage tail
  obtain ⟨π,v,m,g,u,e⟩ := Valuation.factor d M
  refine ⟨π,v,g,u,?_⟩
  unfold index
  rw [Valuation.index_eq d M π v (m+1) g u e]
  exact e
end
end
end R6.Normalization
