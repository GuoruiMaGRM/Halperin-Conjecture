import TwoStep
namespace R6.StageChoice
open TwoStep MvPolynomial RingTheory.Sequence
noncomputable section
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k

def FromTail (P : List S) (a : S) (l : List S)
    (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a)) : Prop :=
  ∃ φ : D.frame.A →+* S, FreeTower.Built l D.frame.A φ ∧
    D.U = (Denominator.outside D.frame.A).map
      ((Ideal.Quotient.mk (Ideal.ofList P)).comp (FreeStep.extend φ a))

theorem existsPair (w : σ → ℕ) (P : List S) (a : S) (l : List S)
    (reg : IsRegular S (P ++ a::l))
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (fin : Module.Finite k (S ⧸ Ideal.ofList (P ++ a::l))) :
    ∃ D, FromTail P a l D := by
  obtain ⟨A,r,dom,φ,b,free,finite,_⟩ := ParameterRing.atStage w P a l reg hom fin
  let ψ := (Ideal.Quotient.mk (Ideal.ofList P)).comp (FreeStep.extend φ a)
  let F : Denominator.Frame (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a)
      ((Denominator.outside A).map ψ) :=
    { A := A
      ring := r
      dom := dom
      alg := ψ.toAlgebra
      free := free
      finite := finite
      eq := congrArg (Ideal.Quotient.mk _) (FreeStep.var φ a).symm
      denominators := rfl }
  exact ⟨build F,φ,b,rfl⟩

theorem proper (P l : List S) (reg : IsRegular S (P ++ l)) : Ideal.ofList P ≠ ⊤ := by
  intro e
  apply reg.top_ne_smul
  rw [Ideal.ofList_append,e,top_sup_eq]
  exact (Ideal.mul_top _).symm

variable [Fintype σ] {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (reg : IsRegular (MvPolynomial σ k) (O.map f))
    (nil : ∀ i, X i ∈ (Ideal.ofList (O.map f)).radical)
include hom pos reg nil in
theorem stage (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l) :
    ∃ D, FromTail (P.map f) (f i) (l.map f) D := by
  have eq : O.map f = P.map f ++ f i :: l.map f := by rw [e,List.map_append,List.map_cons]
  refine existsPair w _ _ _ (eq ▸ reg) ?_
    (FreeTower.transport _ _ (congrArg Ideal.ofList eq) (BranchPass.terminalFinite _ nil))
  rw [← eq]
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_,pos j,hom j⟩

def chosen (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l) :=
  (stage hom pos reg nil P i l e).choose
end
end R6.StageChoice
