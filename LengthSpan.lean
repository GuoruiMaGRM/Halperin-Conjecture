import BranchTheorem
namespace R6.LengthSpan
open MvPolynomial FreeSpan FreeStep Concrete Cancellation
noncomputable section
variable {k σ I A B : Type} [Field k] [Fintype I] [CommRing A] [CommRing B]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {J : Ideal (MvPolynomial σ k)} {e : I → MvPolynomial σ k}

theorem enlarge {φ : A →+* S} {ψ : B →+* S} (inc : ∀ a, ∃ b, ψ b = φ a)
    (hs : HomSpan w J φ e) : HomSpan w J ψ e := by
  choose t ht using inc
  intro n x hx
  obtain ⟨u,hu⟩ := hs n x hx
  exact ⟨t ∘ u,by simpa only [total,Function.comp_apply,ht] using hu⟩

theorem lift (ψ : A →+* S) (l : List S)
    (inc : ∀ a ∈ l, ∃ b, ψ b = a) (st : Stable w J)
    (hom : ∀ a ∈ l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w a d)
    (hs : HomSpan w (J ⊔ Ideal.ofList l) ψ e) : HomSpan w J ψ e := by
  induction l generalizing J with
  | nil => simpa using hs
  | cons a l ih =>
    obtain ⟨d,pos,h⟩ := hom a List.mem_cons_self
    obtain ⟨b,hb⟩ := inc a List.mem_cons_self
    rw [Ideal.ofList_cons,← sup_assoc] at hs
    have old := ih (fun x hx => inc x (List.mem_cons_of_mem _ hx)) (stablePlus st h)
      (fun x hx => hom x (List.mem_cons_of_mem _ hx)) hs
    apply enlarge _ (FreeSpan.lift pos h st old)
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨u,hu⟩ := hp
      obtain ⟨v,hv⟩ := hq
      exact ⟨u+v,by rw [map_add,map_add,hu,hv]⟩
    | monomial n c =>
      refine ⟨c * b^n,?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hb,map_mul,map_pow,
        FreeStep.const,FreeStep.var]

theorem count (li : Independent J (C : k →+* S) e)
    (sp : HomSpan w J (C : k →+* S) e) :
    Fintype.card I = Module.finrank k (S ⧸ J) := by
  let b := fun i => Ideal.Quotient.mk J (e i)
  have eq (u : I → k) : Ideal.Quotient.mk J (total C e u) = ∑ i, u i • b i := by
    rw [total,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap,Algebra.smul_def]
  have h : LinearIndependent k b := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu
    exact li u (Ideal.Quotient.eq_zero_iff_mem.mp ((eq u).trans hu))
  have top : ⊤ ≤ Submodule.span k (Set.range b) := by
    intro x _
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u,hu⟩ := spans sp x
    exact (Submodule.mem_span_range_iff_exists_fun k).mpr
      ⟨u,(eq u).symm.trans (Ideal.Quotient.eq.mpr hu).symm⟩
  exact (Module.finrank_eq_card_basis (Basis.mk h top)).symm

def tail (l : List S) : MvPolynomial (Fin l.length) k →+* S := (aeval l.get).toRingHom
def params (a : S) (l : List S) := extend (tail l) a

theorem span (w : σ → ℕ) (P : List S) (a : S) (l : List S)
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (eq : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (S ⧸ J)) :
    ∃ (I : Type) (_ : Fintype I) (e : I → S),
      Fintype.card I = Module.finrank k (S ⧸ J) ∧ Spans (Ideal.ofList P) (params a l) e := by
  have st := ParameterRing.stable w (P ++ a::l) (by
    intro x hx
    obtain ⟨d,_,h⟩ := hom x hx
    exact ⟨d,h⟩)
  rw [eq] at st
  obtain ⟨I,fi,b,hb,sp⟩ := FreeTower.bottom st fin
  refine ⟨I,fi,b,count hb sp,spans (lift (w:=w) _ (a::l) ?_ ?_ ?_ ?_)⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨Polynomial.X,FreeStep.var _ _⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    refine ⟨Polynomial.C (X i),?_⟩
    rw [params,FreeStep.const]
    exact aeval_X _ _
  · apply ParameterRing.stable
    intro x hx
    obtain ⟨d,_,h⟩ := hom x (List.mem_append_left _ hx)
    exact ⟨d,h⟩
  · exact fun x hx => hom x (List.mem_append_right _ hx)
  · rw [← Ideal.ofList_append,eq]
    apply enlarge _ sp
    intro c
    refine ⟨Polynomial.C (C c),?_⟩
    rw [params,FreeStep.const]
    exact aeval_C _ _
end
end R6.LengthSpan
