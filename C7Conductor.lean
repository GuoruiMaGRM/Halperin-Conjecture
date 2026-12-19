import C7Lift
import C7FrobBound
namespace R6.C7
open TwoStep ReducedFibre MvPolynomial FreeStep FreeSpan Cancellation RingTheory.Sequence
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k} {J : Ideal (MvPolynomial σ k)}
local notation "Q" => (MvPolynomial σ k ⧸ Ideal.ofList P)
set_option maxHeartbeats 700000 in
omit [Fintype σ] in
include p in
theorem stageEstimate (l : List S)
    (reg : IsRegular S (P ++ a::l))
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    {d : ℕ} (pos : 0 < d) (ha : IsWeightedHomogeneous w a d)
    (eqJ : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (S ⧸ J))
    (D : Pair Q (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D)
    {I : Type} [Fintype I] (e : I → S) (u : I → ℕ)
    (he : ∀ i, IsWeightedHomogeneous w (e i) (u i))
    (ind : Independent J (C : k →+* S) e) (sp : Spans J (C : k →+* S) e) :
    ∃ m, Conductor D m ∧ m ≤ ∑ i, u i / d := by
  letI : Nontrivial Q := Ideal.Quotient.nontrivial (StageChoice.proper _ _ reg)
  letI : CharP Q p := charP_of_injective_ringHom (algebraMap k Q).injective p
  letI := Normalization.stage tail
  let r := Module.finrank k (S ⧸ J)
  have kill : Kill D.T (p^r) := nilStage w l hom eqJ fin D tail
    ((Nat.le_succ r).trans (Bounds.growth (Fact.out : p.Prime).two_le r))
  obtain ⟨φ,b,den⟩ := tail
  obtain ⟨char,split⟩ := splitTail (p:=p) b
  letI := char
  have st := ParameterRing.stable w P (fun x hx => by
    obtain ⟨n,_,h⟩ := hom x (List.mem_append_left _ hx)
    exact ⟨n,h⟩)
  have seq := Sequence.fromMathlib P reg.toIsWeaklyRegular
  rw [Ideal.ofList_append,Ideal.ofList_cons,← sup_assoc] at eqJ
  rw [← eqJ] at ind sp
  obtain ⟨old,hs⟩ := fixedTower b (stablePlus st ha) seq.2
    (fun x hx => hom x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
    (fun i => ⟨u i,he i⟩) ind sp
  let f := Ideal.Quotient.mk (Ideal.ofList P)
  let ψ := f.comp (extend φ a)
  have eq (v : I → Polynomial D.frame.A) : f (total (extend φ a) e v) =
      ∑ i, ψ (v i)*f (e i) := by simp only [total,map_sum,map_mul,ψ,RingHom.comp_apply]
  refine frobBound D ψ (by simp only [ψ,RingHom.comp_apply,FreeStep.var]; rfl)
    den (f ∘ e) d pos u ?_ ?_ ?_ split kill
  · intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v,hv⟩ := spans (FreeSpan.lift pos ha st hs) x
    exact ⟨v,(Ideal.Quotient.eq.mpr hv).trans (eq _)⟩
  · intro v hv
    exact independent φ a e seq.1 old v (Ideal.Quotient.eq_zero_iff_mem.mp ((eq v).trans hv))
  · intro i q
    obtain ⟨v,hv,le⟩ := liftDeg pos ha st hs _ _ ((he i).pow q)
    refine ⟨v,?_,fun j => ?_⟩
    · change f (e i)^q = _
      rw [← map_pow]
      exact (Ideal.Quotient.eq.mpr hv).trans (eq _)
    · simpa only [smul_eq_mul,mul_comm q] using le j
end
end R6.C7
