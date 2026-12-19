import FreeSpan
namespace R6.FreeTower
open FreeStep FreeSpan Cancellation MvPolynomial Concrete
noncomputable section
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {J : Ideal (MvPolynomial σ k)}

inductive Built : List S → (A : Type) → [CommRing A] → (A →+* S) → Prop where
  | nil : Built [] k C
  | cons {l : List S} {A : Type} [CommRing A] {φ : A →+* S}
      (h : S) (prev : Built l A φ) : Built (h::l) (Polynomial A) (extend φ h)

theorem bottom (st : Stable w J) (fin : Module.Finite k (S ⧸ J)) :
    ∃ (I : Type) (_ : Fintype I) (e : I → S), Independent J (C : k →+* S) e ∧
      HomSpan w J (C : k →+* S) e := by
  classical
  let H : Set (S ⧸ J) := {x | ∃ y : S, ∃ n, IsWeightedHomogeneous w y n ∧ Ideal.Quotient.mk J y = x}
  have sp : Submodule.span k H = ⊤ := by
    apply top_unique
    intro x topmem
    clear topmem
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using MvPolynomial.induction_on' with
    | monomial m c => exact Submodule.subset_span ⟨_,_,isWeightedHomogeneous_monomial w m c rfl,rfl⟩
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  obtain ⟨b,sub,s,li⟩ := exists_linearIndependent k H
  have top : Submodule.span k (Set.range (fun i : b => i.val)) = ⊤ := by
    rw [Subtype.range_coe,s,sp]
  letI := Module.Finite.finite_basis (Basis.mk li top.ge)
  letI := Fintype.ofFinite b
  choose e d he eq using fun i : b => (show ∃ y : S, ∃ n, IsWeightedHomogeneous w y n ∧
    Ideal.Quotient.mk J y = i.val from sub i.property)
  have ev (u : b → k) : Ideal.Quotient.mk J (total C e u) = ∑ i, u i • (i : S ⧸ J) := by
    rw [total,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,eq,← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap,Algebra.smul_def]
  refine ⟨b,inferInstance,e,?_,FreeSpan.base st (fun i => ⟨d i,he i⟩) ?_⟩
  · intro u hu
    exact Fintype.linearIndependent_iff.mp li u ((ev u).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hu))
  · intro x
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (top.ge (show Ideal.Quotient.mk J x ∈ (⊤ : Submodule k (S ⧸ J)) from trivial))
    exact ⟨u,Ideal.Quotient.eq.mp (hu.symm.trans (ev u).symm)⟩

theorem transport (K L : Ideal S) (eq : K = L) (fin : Module.Finite k (S ⧸ K)) :
    Module.Finite k (S ⧸ L) := by subst L; exact fin

theorem tower (l : List S) (st : Stable w J) (reg : Sequence.Seq J l)
    (hom : ∀ f ∈ l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w f d)
    (fin : Module.Finite k (S ⧸ (J ⊔ Ideal.ofList l))) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (φ : A →+* S)
      (I : Type) (_ : Fintype I) (e : I → S),
      Built l A φ ∧ Independent J φ e ∧ HomSpan w J φ e := by
  induction l generalizing J with
  | nil =>
    have f : Module.Finite k (S ⧸ J) := transport _ _ (by rw [Ideal.ofList_nil,sup_bot_eq]) fin
    obtain ⟨I,fi,e,h,g⟩ := bottom st f
    exact ⟨k,inferInstance,inferInstance,C,I,fi,e,.nil,h,g⟩
  | cons h l ih =>
    obtain ⟨d,pos,hd⟩ := hom h List.mem_cons_self
    have f : Module.Finite k (S ⧸ (plus J h ⊔ Ideal.ofList l)) := by
      exact transport _ _ (by rw [Ideal.ofList_cons,plus,sup_assoc]) fin
    obtain ⟨A,r,dom,φ,I,fi,e,b,ind,sp⟩ := ih (stablePlus st hd) reg.2
      (fun x hx => hom x (List.mem_cons_of_mem _ hx)) f
    exact ⟨Polynomial A,inferInstance,inferInstance,extend φ h,I,fi,e,.cons h b,
      independent φ h e reg.1 ind,FreeSpan.lift pos hd st sp⟩
end
end R6.FreeTower
