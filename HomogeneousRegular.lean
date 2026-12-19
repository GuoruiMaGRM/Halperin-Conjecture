import CoordinateSequence
namespace R6.HomogeneousRegular
open MvPolynomial Ideals Cancellation RingTheory.Sequence
noncomputable section

theorem radical {R : Type} [CommRing R] (P l : List R) (a : R) (q : ℕ) :
    (Ideal.ofList (P ++ a::l)).radical ≤
      (Ideal.ofList (a :: (P ++ l.map (fun x => x^q)))).radical := by
  apply Ideal.radical_le_radical_iff.mpr
  apply Ideal.span_le.mpr
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact Ideal.le_radical (Ideal.subset_span (List.mem_cons_of_mem _
      (List.mem_append_left _ h)))
  rcases List.mem_cons.mp h with rfl | h
  · exact Ideal.le_radical (Ideal.subset_span List.mem_cons_self)
  exact ⟨q,Ideal.subset_span (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_map.mpr ⟨x,h,rfl⟩)))⟩

theorem regularQuotient {R : Type} [CommRing R] (J : Ideal R) (a : R) (h : Reg J a) :
    IsSMulRegular (R ⧸ (J • ⊤ : Submodule R R)) a := by
  rw [show (J • ⊤ : Submodule R R) = J from Ideal.mul_top J]
  intro x y eq
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk J (a*x) = Ideal.Quotient.mk J (a*y) at eq
  apply Ideal.Quotient.eq.mpr
  apply h
  rw [mul_sub]
  exact Ideal.Quotient.eq.mp eq

variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k
variable {w d : σ → ℕ} {f : σ → MvPolynomial σ k} {O : List σ}

theorem proper (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (O : List σ) : Ideal.ofList (O.map f) ≠ ⊤ := by
  let U := entries (O.map f)
  have h : Ideal.span U ≤ Weighted.testIdeal w (⊥ : Ideal S) 0 := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Weighted.generator w _ _ _ _ (hom i) (.inr (pos i))
  intro eq
  have one : (1 : S) ∈ Ideal.span U := (show (1 : S) ∈ Ideal.ofList (O.map f) by rw [eq]; trivial)
  have e : weightedHomogeneousComponent w 0 ((1 : S)*1) = 0 := h one 1
  rw [one_mul,(isWeightedHomogeneous_one k w).weightedHomogeneousComponent_same] at e
  exact one_ne_zero e

variable [Fintype σ]

theorem cancel (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (hd : O.Nodup)
    (nil : ∀ i : σ, X i ∈ (Ideal.ofList (O.map f)).radical)
    (P l : List S) (a : S) (e : O.map f = P ++ a::l) : Reg (Ideal.ofList P) a := by
  classical
  have hh (x : S) (hx : x ∈ O.map f) : ∃ m, 1 ≤ m ∧ IsWeightedHomogeneous w x m := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨d i,pos i,hom i⟩
  rw [e] at hh nil
  have old : ∀ x ∈ entries P, ∃ b, IsWeightedHomogeneous w x b := by
    intro x hx
    obtain ⟨b,_,hb⟩ := hh x (List.mem_append_left _ hx)
    exact ⟨b,hb⟩
  have later : ∀ x ∈ entries l, ∃ b, 1 ≤ b ∧ IsWeightedHomogeneous w x b :=
    fun x hx => hh x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
  intro x hx
  have each (m : ℕ) : weightedHomogeneousComponent w m x ∈ Ideal.ofList P := by
    let q := m+1
    have len : O.length = (P ++ l.map (fun y => y^q)).length+1 := by
      have hl := congrArg List.length e
      simp only [List.length_map,List.length_append,List.length_cons] at hl ⊢
      omega
    have reg := CoordinateSequence.cancel O hd a _ len (fun i => radical P l a q (nil i))
    rw [Ideal.ofList_append,← spanPow] at reg
    have inc : Ideal.ofList P ≤ L P l q := le_sup_left
    exact Weighted.project_mem old later (q:=q) (by simp [q]) (reg x (inc hx))
  rw [← sum_weightedHomogeneousComponent w x,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w:=w) x)]
  exact Ideal.sum_mem _ (fun i _ => each i)

theorem regular (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O) (hd : O.Nodup)
    (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f))) : IsRegular S (O.map f) := by
  have nil := Terminal.coordinateNil hom wp all fin
  constructor
  · constructor
    intro i hi
    have e := (List.take_append_drop i (O.map f)).symm
    rw [List.drop_eq_getElem_cons hi] at e
    exact regularQuotient _ _ (cancel hom pos hd nil _ _ _ e)
  · rw [show (Ideal.ofList (O.map f) • ⊤ : Submodule S S) = Ideal.ofList (O.map f)
        from Ideal.mul_top _]
    exact (proper hom pos O).symm
end
end R6.HomogeneousRegular
