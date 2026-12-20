import Standard.SingularRing
import Standard.SerreLifting
noncomputable section
namespace Standard
namespace Singular
open Ordinary
variable (t : CartanSerre) {X : TopCat.{0}}
theorem finiteTransfer (c : Comparison) (el : elliptic X) : finiteEll X :=
  ⟨el.1,transferFinite (c.e X) el.2.1,el.2.2⟩
theorem chiTransfer (c : Comparison) (X : TopCat.{0}) : euler X = chi X := by
  apply congrArg finsum
  funext i
  rw [(c.e X i).finrank_eq]
theorem nnTransfer (c : Comparison) (law : EulerLaw) : Nonnegative := by
  intro X cx ex
  rw [chiTransfer c]
  exact law X cx (finiteTransfer c ex)

theorem totalMul {D : Type} [Ring D] [Algebra ℚ D] (l : SumH X ≃ₗ[ℚ] D)
    (hp : ∀ m n (a : cycles X m) (b : cycles X n),
      l (atom (pair a b)) = l (atom a) * l (atom b)) (u v : SumH X) :
    l (timesH X u v) = l u * l v := by
  induction u using atoms with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb,add_mul]
  | pure m a =>
    induction v using atoms with
    | zero => simp
    | add b c hb hc => simp only [map_add,hb,hc,mul_add]
    | pure n b => rw [compute,hp]

theorem quotientTransfer (h : Associative) (t : CartanSerre) (law : StructureLaw) :
    PositiveQuotient h := by
  intro X cx ex hx
  rw [chiTransfer t.toComparison] at hx
  obtain ⟨k,w,d,f,hw,ev,hd,hom,e,prod,grade⟩ :=
    law X cx (finiteTransfer t.toComparison ex) hx
  let D := MvPolynomial (Fin k) ℚ ⧸ Ideal.span (Set.range f)
  let l := (whole t.toComparison X).trans e
  have hm : ∀ a b : (total h X).A, l (a*b) = l a * l b := by
    apply totalMul l
    intro m n a b
    obtain ⟨u,v,z,hu,hv,hz,he⟩ := t.cup_map X m n a b
    simp only [l,LinearEquiv.trans_apply,← hu,← hv,← he,prod _ _ u v z hz]
  let g : (total h X).A ≃ₗ[ℚ] D := l
  have hg : g 1 = 1 := by
    obtain ⟨a,ha⟩ := g.surjective 1
    have step : g (1*a) = g 1 * g a := hm _ _
    rwa [one_mul,ha,mul_one,eq_comm] at step
  let E : (total h X).A ≃ₐ[ℚ] D := AlgEquiv.ofLinearEquiv g hg hm
  refine ⟨k,w,d,f,hw,ev,hd,hom,E.symm,?_⟩
  intro n u hu
  obtain ⟨z,hz⟩ := grade n u hu
  refine ⟨(t.e X n).symm z,E.eq_symm_apply.mpr ?_⟩
  change e (whole t.toComparison X (put X n ((t.e X n).symm z))) = _
  rw [wholePut,LinearEquiv.apply_symm_apply,hz]
end Singular

open Singular
theorem halperinLiterature (h : Ordinary.Associative) (cw : CWApprox)
    (wi : Hatcher) (cs : Nonempty CartanSerre) (nn : EulerLaw)
    (pos : StructureLaw) (ss : Vertex.Serre h) : Conjecture := by
  obtain ⟨t⟩ := cs
  exact halperin26 h cw (weakTransfer wi t.toComparison) (nnTransfer t.toComparison nn)
    (quotientTransfer h t pos) ss

open R6.SerreSpaces

/-- Version of input 7 restricted to surjective maps satisfying Serre's
finite-polyhedron lifting condition (Chapter II, §2, p. 443). -/
def Serre1951 (h : Ordinary.Associative) : Prop :=
  ∀ (f : Fibration) (x : fibre f), SerreLifting.ConditionR f.p →
    SimplyConnectedSpace f.base → SimplyConnectedSpace (fibre f) →
    finiteFamily (H (fibre f)) → Nonempty (Vertex.Second h f x)

/-- Neither a new lifting hypothesis on the fibration nor a comparison
between different filtered complexes is required from the caller. -/
theorem halperin1951 (h : Ordinary.Associative) (cw : CWApprox)
    (wi : Hatcher) (cs : Nonempty CartanSerre) (nn : EulerLaw)
    (pos : StructureLaw) (ss : Serre1951 h) : Conjecture :=
  halperinLiterature h cw wi cs nn pos (fun f x => ss f x (SerreLifting.conditionR f))
end Standard
