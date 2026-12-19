import MultiplicationTable
namespace R6.CoefficientRing
open MvPolynomial
noncomputable section
variable {k σ ι τ : Type} [Field k]
local notation "S" => MvPolynomial σ k

def inc (A : Subalgebra ℤ k) : A →+* k := A.val.toRingHom

theorem injective (A : Subalgebra ℤ k) : Function.Injective (inc A) :=
  fun _ _ h => Subtype.ext h

theorem collect [Fintype ι] [Fintype τ] (g : ι → S) (h : τ → k) :
    ∃ A : Subalgebra ℤ k, Algebra.FiniteType ℤ A ∧
      (∀ i, ∃ p, MvPolynomial.map (inc A) p = g i) ∧ (∀ j, ∃ c, inc A c = h j) := by
  classical
  let s := (Finset.univ.biUnion fun i => (g i).coeffs) ∪ (Finset.univ.image h)
  let A := Algebra.adjoin ℤ (s : Set k)
  have lift (x : k) (hx : x ∈ s) : ∃ r, inc A r = x :=
    ⟨⟨x,Algebra.subset_adjoin hx⟩,rfl⟩
  refine ⟨A,A.fg_iff_finiteType.mp ⟨s,rfl⟩,?_,fun j =>
    lift _ (Finset.mem_union_right _ (Finset.mem_image_of_mem h (Finset.mem_univ j)))⟩
  intro i
  have aux (m : σ →₀ ℕ) : ∃ r, inc A r = coeff m (g i) := by
    by_cases z : coeff m (g i) = 0
    · exact ⟨0,(map_zero _).trans z.symm⟩
    exact lift _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ i,coeff_mem_coeffs m z⟩))
  choose c hc using aux
  exact ⟨∑ m ∈ (g i).support, monomial m (c m),by
    simp only [map_sum,map_monomial,hc]
    exact (as_sum (g i)).symm⟩

variable [Fintype σ] {I : Type} [Fintype I]
local notation "T" => Option (I × σ)

theorem gather (f y : σ → S) (b : I → S) (u : T → I → k) (a : T → σ → S)
    (z : σ → σ → S) :
    ∃ A : Subalgebra ℤ k, Algebra.FiniteType ℤ A ∧
      ∃ (F Y : σ → MvPolynomial σ A) (B : I → MvPolynomial σ A) (U : T → I → A)
        (H : T → σ → MvPolynomial σ A) (Z : σ → σ → MvPolynomial σ A),
        (∀ i, MvPolynomial.map (inc A) (F i) = f i) ∧
        (∀ i, MvPolynomial.map (inc A) (Y i) = y i) ∧
        (∀ i, MvPolynomial.map (inc A) (B i) = b i) ∧
        (∀ t i, inc A (U t i) = u t i) ∧
        (∀ t i, MvPolynomial.map (inc A) (H t i) = a t i) ∧
        (∀ i j, MvPolynomial.map (inc A) (Z i j) = z i j) := by
  let g : σ ⊕ σ ⊕ I ⊕ (T × σ) ⊕ (σ × σ) → S :=
    Sum.elim f (Sum.elim y (Sum.elim b (Sum.elim (Function.uncurry a) (Function.uncurry z))))
  obtain ⟨A,ft,p,c⟩ := collect g (Function.uncurry u)
  choose G hG using p
  choose C hC using c
  open Sum in
    exact ⟨A,ft,fun i => G (inl i),fun i => G (inr (inl i)),fun i => G (inr (inr (inl i))),
      fun t i => C (t,i),fun t i => G (inr (inr (inr (inl (t,i))))),
      fun i j => G (inr (inr (inr (inr (i,j))))),fun i => hG (inl i),
      fun i => hG (inr (inl i)),fun i => hG (inr (inr (inl i))),fun t i => hC (t,i),
      fun t i => hG (inr (inr (inr (inl (t,i))))),fun i j => hG (inr (inr (inr (inr (i,j)))))⟩
end
end R6.CoefficientRing
