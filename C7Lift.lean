import C7Signed
namespace R6.C7
open FreeStep FreeSpan FreeTower Cancellation MvPolynomial Concrete
noncomputable section
variable {k σ A I : Type} [Field k] [CommRing A] [Fintype I]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {J : Ideal (MvPolynomial σ k)} {h : MvPolynomial σ k}
    {φ : A →+* MvPolynomial σ k} {e : I → MvPolynomial σ k}

theorem liftDeg [Nontrivial A] {d : ℕ} (pos : 0 < d) (hom : IsWeightedHomogeneous w h d)
    (stable : Stable w J) (hs : HomSpan w (plus J h) φ e) :
    ∀ n : ℕ, ∀ x : S, IsWeightedHomogeneous w x n →
      ∃ u, x - total (extend φ h) e u ∈ J ∧ ∀ i, d*(u i).natDegree ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    obtain ⟨u,hu,he⟩ := hs n x hx
    obtain ⟨z,hz⟩ := (memPlus J h _).mp hu
    have eq := stable n _ hz
    rw [map_sub,map_sub,hx.weightedHomogeneousComponent_same,he.weightedHomogeneousComponent_same,
      Grading.componentMul hom] at eq
    by_cases lt : n < d
    · rw [if_pos lt,sub_zero] at eq
      refine ⟨fun i => Polynomial.C (u i),?_⟩
      have E : total (extend φ h) e (fun i => Polynomial.C (u i)) = total φ e u := by
        simp only [total,FreeStep.const]
      rw [E]
      exact ⟨eq,fun i => by simp⟩
    rw [if_neg lt] at eq
    obtain ⟨v,hv,ev⟩ := ih (n-d) (by omega) _
      (weightedHomogeneousComponent_isWeightedHomogeneous (w:=w) (n-d) z)
    refine ⟨fun i => Polynomial.C (u i) + Polynomial.X * v i,?_⟩
    rw [FreeStep.cons]
    constructor
    · rw [← sub_sub]
      have aux := J.add_mem eq (J.mul_mem_left h hv)
      rwa [mul_sub,sub_add_sub_cancel] at aux
    · intro i
      apply le_trans (Nat.mul_le_mul_left d (Polynomial.natDegree_add_le _ _))
      rw [Polynomial.natDegree_C,max_eq_right (Nat.zero_le _)]
      apply le_trans (Nat.mul_le_mul_left d Polynomial.natDegree_mul_le)
      rw [Polynomial.natDegree_X,Nat.mul_add,Nat.mul_one]
      have := ev i
      omega


theorem fixedTower {l : List S} (built : Built l A φ) (st : Stable w J)
    (reg : Sequence.Seq J l) (hom : ∀ x ∈ l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (he : ∀ i, ∃ d, IsWeightedHomogeneous w (e i) d)
    (ind : Independent (J ⊔ Ideal.ofList l) (C : k →+* S) e)
    (sp : Spans (J ⊔ Ideal.ofList l) (C : k →+* S) e) :
    Independent J φ e ∧ HomSpan w J φ e := by
  induction built generalizing J with
  | nil =>
    simp only [Ideal.ofList_nil,sup_bot_eq] at ind sp
    exact ⟨ind,FreeSpan.base st he sp⟩
  | @cons l A ring φ h b ih =>
    obtain ⟨d,hd,hh⟩ := hom _ List.mem_cons_self
    rw [Ideal.ofList_cons,← sup_assoc] at ind sp
    obtain ⟨u,v⟩ := ih (stablePlus st hh) reg.2 (fun x hx => hom _ (List.mem_cons_of_mem _ hx)) ind sp
    have dom : IsDomain A := (FrobeniusSplit.built b).choose
    exact ⟨independent φ h e reg.1 u,FreeSpan.lift hd hh st v⟩

theorem splitTail {l : List S} (built : Built l A φ) {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExpChar A p ∧ ∀ n : ℕ, FrobeniusSplit.Split A (p^n) := by
  induction built with
  | nil => exact ⟨inferInstance,fun n => FrobeniusSplit.retract (iterateFrobenius k p n)⟩
  | cons _ _ ih =>
    letI := ih.1
    exact ⟨inferInstance,fun n => FrobeniusSplit.polynomial (p:=p) n (ih.2 n)⟩

theorem homogeneousBasis (J : Ideal S) (fin : Module.Finite k (S ⧸ J)) (w : σ → ℕ) :
    ∃ (I : Type) (_ : Fintype I) (e : I → S) (a : I → ℕ)
      (b : Basis I k (S ⧸ J)), (∀ i, IsWeightedHomogeneous w (e i) (a i)) ∧
        (∀ i, Ideal.Quotient.mk J (e i) = b i) ∧ Independent J (C : k →+* S) e ∧
        Spans J (C : k →+* S) e := by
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
  refine ⟨b,inferInstance,e,d,Basis.mk li top.ge,he,(fun i => by simp [eq]),?_,?_⟩
  · intro u hu
    exact Fintype.linearIndependent_iff.mp li u ((ev u).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hu))
  · intro x
    obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (top.ge (show Ideal.Quotient.mk J x ∈ (⊤ : Submodule k (S ⧸ J)) from trivial))
    exact ⟨u,Ideal.Quotient.eq.mp (hu.symm.trans (ev u).symm)⟩

end
end R6.C7
