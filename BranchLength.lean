import BranchFrac
import BranchDegree
namespace R6.BranchLength
open MvPolynomial TwoStep ReducedFibre Canonical LengthSpan IsLocalRing
noncomputable section
variable {k σ L : Type} [Field k] [CommRing L] [IsDomain L] [IsLocalRing L]
local notation "S" => MvPolynomial σ k
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k} {J : Ideal (MvPolynomial σ k)}
theorem estimate (w : σ → ℕ) (l : List S)
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (eq : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (S ⧸ J))
    [alg : Algebra k L] (v : (S ⧸ Ideal.ofList P) →+* L)
    (compat : ∀ c : k, v (Ideal.Quotient.mk _ (C c)) = algebraMap k L c)
    (frac : ∀ y : L, ∃ s x, v s ≠ 0 ∧ y*v s = v x)
    (inj : Function.Injective (LocalBasis.resMap k
      (fun j : Fin l.length => v (Ideal.Quotient.mk _ (l.get j)))))
    {e : ℕ} (pos : 0 < e) (nx : v (Ideal.Quotient.mk _ a) ≠ 0)
    (ram : ∃ π u : L, maximalIdeal L = Ideal.span {π} ∧ IsUnit u ∧
      v (Ideal.Quotient.mk _ a) = π^e*u) :
    BranchDegree.Chain (v.comp ((Ideal.Quotient.mk (Ideal.ofList P)).comp (params a l))) inj e (Module.finrank k (S ⧸ J)) := by
  obtain ⟨I,fi,b,count,sp⟩ := LengthSpan.span w P a l hom eq fin
  let q := Ideal.Quotient.mk (Ideal.ofList P)
  let φ := q.comp (params a l)
  let ψ := v.comp φ
  have lim : BranchRank.Bound ψ (Module.finrank k (S ⧸ J)) := by
    rw [← count]
    apply BranchRank.bound φ v (q ∘ b) _ frac
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u,hu⟩ := sp z
    refine ⟨u,?_⟩
    simpa only [FreeStep.total,map_sum,map_mul,Function.comp_apply,φ,q,RingHom.comp_apply]
      using Ideal.Quotient.eq.mpr hu
  have hx : ψ Polynomial.X = v (q a) := by
    simp only [ψ,φ,params,RingHom.comp_apply,FreeStep.var]
  obtain ⟨π,u,g,_,r⟩ := ram
  apply BranchDegree.chain ψ inj _ pos (by rw [hx]; exact nx) g ⟨u,hx.trans r⟩ lim
  let t := fun j : Fin l.length => v (q (l.get j))
  have iden : (v.comp (q.comp (LengthSpan.tail l))) =
      (aeval t : MvPolynomial (Fin l.length) k →ₐ[k] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,LengthSpan.tail,AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,aeval_C]
      exact compat c
    · intro i
      simp only [RingHom.comp_apply,LengthSpan.tail,AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom,aeval_X]
      rfl
  intro c
  simp only [ψ,φ,params,RingHom.comp_apply,FreeStep.const]
  exact congrArg (residue L) (DFunLike.congr_fun iden c)

variable [Fintype σ]
set_option maxHeartbeats 250000 in
theorem chain (w : σ → ℕ) (l : List S)
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (eq : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (S ⧸ J))
    (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) (M : MaximalSpectrum (closure D)) :
    letI := algV D M k
    BranchDegree.Chain ((intoV D M).comp ((Ideal.Quotient.mk (Ideal.ofList P)).comp (params a l)))
      (ρ:=LocalBasis.resMap k (fun j : Fin l.length => intoV D M (Ideal.Quotient.mk (Ideal.ofList P) (l.get j)))) (LocalPass.residueIndependent l D tail M)
      (Normalization.index tail M) (Module.finrank k (S ⧸ J)) := by
  letI := algV D M k
  have est := estimate (alg:=algV D M k) (P:=P) (a:=a) (J:=J) (L:=V D M) w l hom eq fin (intoV D M) (fun _ => rfl) (BranchFrac.fractions D M)
  exact est (LocalPass.residueIndependent l D tail M) (Normalization.positive tail M)
    (nonzero D M) (Normalization.ramification tail M)
set_option maxHeartbeats 250000 in
theorem product (w : σ → ℕ) (l : List S)
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (eq : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (S ⧸ J))
    (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) (M : MaximalSpectrum (closure D)) :
    letI := algV D M k
    ResidueDegree.DegreeBound (A:=MvPolynomial (Fin l.length) k) (L:=ResidueField (V D M))
      (ρ:=LocalBasis.resMap k (fun j : Fin l.length => intoV D M (Ideal.Quotient.mk (Ideal.ofList P) (l.get j)))) (LocalPass.residueIndependent l D tail M)
      (Normalization.index tail M) (Module.finrank k (S ⧸ J)) := by
  letI := algV D M k
  have h := chain w l hom eq fin D tail M
  exact BranchDegree.total h
end
end R6.BranchLength
