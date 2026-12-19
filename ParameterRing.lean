import Denominator
namespace R6.ParameterRing
open FreeStep FreeSpan FreeTower Cancellation MvPolynomial Concrete RingTheory.Sequence
noncomputable section
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k

theorem finiteFree {A I : Type} [CommRing A] [Fintype I] (J : Ideal S) (φ : A →+* S)
    (e : I → S) (ind : Independent J φ e) (sp : Spans J φ e) :
    letI : Algebra A (S ⧸ J) := ((Ideal.Quotient.mk J).comp φ).toAlgebra
    Module.Free A (S ⧸ J) ∧ Module.Finite A (S ⧸ J) := by
  letI : Algebra A (S ⧸ J) := ((Ideal.Quotient.mk J).comp φ).toAlgebra
  let b := fun i => Ideal.Quotient.mk J (e i)
  have eq (u : I → A) : Ideal.Quotient.mk J (total φ e u) = ∑ i, u i • b i := by
    rw [total,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_mul,Algebra.smul_def]; rfl)
  have li : LinearIndependent A b := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu
    exact ind u (Ideal.Quotient.eq_zero_iff_mem.mp ((eq u).trans hu))
  have top : ⊤ ≤ Submodule.span A (Set.range b) := by
    intro x _
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u,hu⟩ := sp x
    exact (Submodule.mem_span_range_iff_exists_fun A).mpr
      ⟨u,(eq u).symm.trans (Ideal.Quotient.eq.mpr hu).symm⟩
  exact ⟨Module.Free.of_basis (Basis.mk li top),Module.Finite.of_basis (Basis.mk li top)⟩

theorem stable (w : σ → ℕ) (P : List S) (hom : ∀ f ∈ P, ∃ d, IsWeightedHomogeneous w f d) :
    Stable w (Ideal.ofList P) := by
  induction P with
  | nil =>
    rw [Ideal.ofList_nil]
    intro n x hx
    have e : x = 0 := hx
    rw [e,map_zero]
    exact Submodule.zero_mem _
  | cons h l ih =>
    rw [Ideal.ofList_cons,sup_comm]
    obtain ⟨d,hd⟩ := hom h List.mem_cons_self
    exact stablePlus (ih (fun f hf => hom f (List.mem_cons_of_mem _ hf))) hd

theorem atStage (w : σ → ℕ) (P : List S) (h : S) (l : List S)
    (reg : IsRegular S (P ++ h::l))
    (hom : ∀ f ∈ P ++ h::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w f d)
    (fin : Module.Finite k (S ⧸ Ideal.ofList (P ++ h::l))) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (φ : A →+* S),
      Built l A φ ∧
      let ψ := (Ideal.Quotient.mk (Ideal.ofList P)).comp (extend φ h)
      letI : Algebra (Polynomial A) (S ⧸ Ideal.ofList P) := ψ.toAlgebra
      Module.Free (Polynomial A) (S ⧸ Ideal.ofList P) ∧
      Module.Finite (Polynomial A) (S ⧸ Ideal.ofList P) ∧
      Nonempty (Denominator.Frame (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ h)
        ((Denominator.outside A).map ψ)) := by
  have st := stable w P (fun f hf => by
    obtain ⟨d,_,hd⟩ := hom f (List.mem_append_left _ hf)
    exact ⟨d,hd⟩)
  obtain ⟨d,pos,hd⟩ := hom h (List.mem_append_right _ List.mem_cons_self)
  have seq := Sequence.fromMathlib P reg.toIsWeaklyRegular
  have fin' : Module.Finite k (S ⧸ (plus (Ideal.ofList P) h ⊔ Ideal.ofList l)) :=
    transport _ _ (by rw [Ideal.ofList_append,Ideal.ofList_cons,plus,sup_assoc]) fin
  obtain ⟨A,r,dom,φ,I,fi,e,b,ind,sp⟩ := tower l (stablePlus st hd) seq.2
    (fun x hx => hom x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) fin'
  have ff := finiteFree _ (extend φ h) e (independent φ h e seq.1 ind)
    (spans (FreeSpan.lift pos hd st sp))
  refine ⟨A,r,dom,φ,b,ff.1,ff.2,?_⟩
  exact ⟨{ A := A
           ring := r
           dom := dom
           alg := ((Ideal.Quotient.mk (Ideal.ofList P)).comp (extend φ h)).toAlgebra
           free := ff.1
           finite := ff.2
           eq := congrArg (Ideal.Quotient.mk _) (FreeStep.var φ h).symm
           denominators := rfl }⟩
end
end R6.ParameterRing
