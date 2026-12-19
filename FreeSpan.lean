import FreeStep
namespace R6.FreeSpan
open FreeStep Cancellation MvPolynomial Concrete
noncomputable section
variable {k σ A I : Type} [Field k] [CommRing A] [Fintype I]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {J : Ideal (MvPolynomial σ k)} {h : MvPolynomial σ k}
    {φ : A →+* MvPolynomial σ k} {e : I → MvPolynomial σ k}

def HomSpan (w : σ → ℕ) (J : Ideal S) (φ : A →+* S) (e : I → S) :=
  ∀ n : ℕ, ∀ x : S, IsWeightedHomogeneous w x n →
    ∃ u, x - total φ e u ∈ J ∧ IsWeightedHomogeneous w (total φ e u) n

theorem spans (hs : HomSpan w J φ e) : Spans J φ e := by
  intro x
  induction x using MvPolynomial.induction_on' with
  | monomial m c =>
    obtain ⟨u,hu,_⟩ := hs _ _ (isWeightedHomogeneous_monomial w m c rfl)
    exact ⟨u,hu⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨fun i => u i + v i,?_⟩
    have eq : total φ e (fun i => u i + v i) = total φ e u + total φ e v := by
      simp only [total,map_add,add_mul,Finset.sum_add_distrib]
    rw [eq,add_sub_add_comm]
    exact J.add_mem hu hv

theorem lift {d : ℕ} (pos : 0 < d) (hom : IsWeightedHomogeneous w h d)
    (stable : Stable w J) (hs : HomSpan w (plus J h) φ e) :
    HomSpan w J (extend φ h) e := by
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
      exact ⟨eq,he⟩
    rw [if_neg lt] at eq
    obtain ⟨v,hv,ev⟩ := ih (n-d) (by omega) _
      (weightedHomogeneousComponent_isWeightedHomogeneous (w:=w) (n-d) z)
    refine ⟨fun i => Polynomial.C (u i) + Polynomial.X * v i,?_⟩
    rw [FreeStep.cons]
    constructor
    · rw [← sub_sub]
      have aux := J.add_mem eq (J.mul_mem_left h hv)
      rwa [mul_sub,sub_add_sub_cancel] at aux
    · apply he.add
      simpa only [Nat.add_sub_of_le (le_of_not_gt lt)] using hom.mul ev

theorem stablePlus (st : Stable w J) {d : ℕ} (hom : IsWeightedHomogeneous w h d) :
    Stable w (plus J h) := by
  intro n x hx
  obtain ⟨z,hz⟩ := (memPlus _ _ _).mp hx
  have eq := st n _ hz
  rw [map_sub,Grading.componentMul hom] at eq
  apply (memPlus _ _ _).mpr
  split at eq
  · exact ⟨0,by rwa [mul_zero]⟩
  · exact ⟨_,eq⟩

theorem base (st : Stable w J) (he : ∀ i, ∃ d, IsWeightedHomogeneous w (e i) d)
    (sp : Spans J (C : k →+* S) e) : HomSpan w J (C : k →+* S) e := by
  intro n x hx
  obtain ⟨u,hu⟩ := sp x
  choose d hd using he
  let v := fun i => if n = d i then u i else 0
  have eq : weightedHomogeneousComponent w n (total C e u) = total C e v := by
    unfold total
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hom : IsWeightedHomogeneous w (C (u i)*e i) (d i) := by
      simpa using (isWeightedHomogeneous_C w (u i)).mul (hd i)
    unfold v
    split
    · next hn => rw [hn,hom.weightedHomogeneousComponent_same]
    · next hn => rw [hom.weightedHomogeneousComponent_ne _ hn,map_zero,zero_mul]
  have mem := st n _ hu
  rw [map_sub,hx.weightedHomogeneousComponent_same,eq] at mem
  exact ⟨v,mem,eq ▸ weightedHomogeneousComponent_isWeightedHomogeneous (w:=w) n (total C e u)⟩
end
end R6.FreeSpan
