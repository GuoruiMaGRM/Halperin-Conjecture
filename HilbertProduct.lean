import HilbertBasis
namespace R6.HilbertProduct
open MvPolynomial Concrete HilbertExact Cancellation
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {w d : σ → ℕ} {f : σ → MvPolynomial σ k}

def factors (d : σ → ℕ) : PowerSeries ℤ := ∏ i, (1 - PowerSeries.X^(d i))

theorem iterate (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (wp : ∀ i, 0 < w i)
    (l : List σ) (J : Ideal S) (st : Stable w J) (reg : Sequence.Seq J (l.map f)) :
    series w (J ⊔ Ideal.ofList (l.map f)) =
      series w J * (l.map (fun i => (1 - PowerSeries.X^(d i) : PowerSeries ℤ))).prod := by
  induction l generalizing J with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons] at reg
    rw [List.map_cons,Ideal.ofList_cons,← sup_assoc,List.map_cons,List.prod_cons,
      ih (plus J (f i)) (FreeSpan.stablePlus st (hom i)) reg.2,
      step wp rfl st (hom i) reg.1,mul_assoc]

theorem product (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (wp : ∀ i, 0 < w i)
    (pos : ∀ i, 0 < d i) (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f))) :
    series w (Ideal.span (Set.range f)) = series w (⊥ : Ideal S) * factors d := by
  classical
  let O := (Finset.univ : Finset σ).toList
  have all (i) : i ∈ O := by simp [O]
  have hd : O.Nodup := Finset.nodup_toList _
  have reg := (HomogeneousRegular.regular hom wp pos all hd fin).toIsWeaklyRegular
  have seq : Sequence.Seq (⊥ : Ideal S) (O.map f) := by
    simpa using (Sequence.fromMathlib (l:=O.map f) [] reg)
  have st : Stable w (⊥ : Ideal S) := by
    intro n x hx
    rw [show x = 0 from hx,map_zero]
    exact Ideal.zero_mem _
  have eq : Ideal.ofList (O.map f) = Ideal.span (Set.range f) := by
    unfold Ideal.ofList
    congr 1
    ext x
    simp [List.mem_map,all,Set.mem_range]
  have h := iterate hom wp O ⊥ st seq
  rw [bot_sup_eq,eq,← List.prod_toFinset _ hd,show O.toFinset = Finset.univ by simp [O]] at h
  exact h

theorem stable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) :
    Stable w (Ideal.span (Set.range f)) := by
  let O := (Finset.univ : Finset σ).toList
  have all (i) : i ∈ O := by simp [O]
  have eq : Ideal.ofList (O.map f) = Ideal.span (Set.range f) := by
    unfold Ideal.ofList
    congr 1
    ext x
    simp [List.mem_map,all,Set.mem_range]
  rw [← eq]
  exact ParameterRing.stable w (O.map f) (Successive.prev hom O)

omit [Fintype σ] in
theorem single {V : Type} [AddCommGroup V] [Module k V] (v : Unit → V) (h : v () ≠ 0) :
    LinearIndependent k v := (linearIndependent_unique_iff _).mpr h

theorem ambient (k : Type) [Field k] (wp : ∀ i, 0 < w i) :
    series w (⊥ : Ideal (MvPolynomial σ k)) * factors w = 1 := by
  classical
  let J := Ideal.span (Set.range (X : σ → MvPolynomial σ k))
  let b := fun _ : Unit => (1 : MvPolynomial σ k)
  let u : Option (Unit × σ) → Unit → k := fun t _ => if t = none then 1 else 0
  have tab : MultiplicationTable.Table J b u := by
    intro t
    rcases t with _|⟨i,j⟩
    · simp [MultiplicationTable.entry,u,FreeStep.total,b]
    · simpa [MultiplicationTable.entry,u,FreeStep.total,b] using
        (show X j ∈ J from Ideal.subset_span (Set.mem_range_self j))
  have hom := isWeightedHomogeneous_X k w
  have proper : J ≠ ⊤ := by
    have h := HomogeneousRegular.proper hom wp (Finset.univ : Finset σ).toList
    simpa [Ideal.ofList,J,List.mem_map,Set.range] using h
  letI := Ideal.Quotient.nontrivial proper
  have li : LinearIndependent k (fun i => Ideal.Quotient.mk J (b i)) :=
    single _ (by simp [b])
  let E := Basis.mk li (MultiplicationTable.span tab).ge
  rw [← product hom wp wp (MultiplicationTable.finite tab)]
  have e := HilbertBasis.polynomial (stable hom) b (fun _ => 0)
    (fun _ => isWeightedHomogeneous_one k w) E (fun i => (Basis.mk_apply li (MultiplicationTable.span tab).ge i).symm)
  simpa using e

theorem formula (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (wp : ∀ i, 0 < w i)
    (pos : ∀ i, 0 < d i) (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f))) :
    series w (Ideal.span (Set.range f)) * factors w = factors d := by
  rw [product hom wp pos fin,mul_right_comm,ambient k wp,one_mul]
end
end R6.HilbertProduct
