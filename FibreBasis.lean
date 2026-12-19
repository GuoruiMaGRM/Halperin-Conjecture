import MainA
namespace R6.FibreBasis
open MvPolynomial TableModel MultiplicationTable FreeStep DualTransfer
noncomputable section
variable {R k K σ I : Type} [CommRing R] [Field k] [Field K] [Fintype σ] [Fintype I]
local notation "S" => MvPolynomial σ R
variable {F : σ → MvPolynomial σ R} {B : I → MvPolynomial σ R}
    {U : Option (I × σ) → I → R} {ι : R →+* k}

theorem dual [DecidableEq I] (tab : Table (Ideal.span (Set.range F)) B U) (inj : Function.Injective ι)
    (e : Basis I k (MvPolynomial σ k ⧸ Ideal.span (Set.range (base ι F))))
    (hb : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.map ι (B i)) = e i) (i : I) :
    ∃ v : (σ →₀ ℕ) → R,
      (∀ p ∈ Ideal.span (Set.range F), form v p = 0) ∧
      (∀ j, form v (B j) = if j = i then 1 else 0) := by
  classical
  let J := Ideal.span (Set.range (base ι F))
  let L := (e.coord i).comp (Ideal.Quotient.mkₐ k J).toLinearMap
  have hl (x) : L x = e.repr (Ideal.Quotient.mk J x) i := rfl
  have kill : ∀ p ∈ J, L p = 0 := by
    intro p hp
    rw [hl,Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero,Finsupp.zero_apply]
  have val (j) : ι (if j = i then 1 else 0) = L (MvPolynomial.map ι (B j)) := by
    rw [hl,hb,Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  obtain ⟨v,hv⟩ := lift ι L (CoordinateDescent.restrict tab ι L kill (fun j => ⟨_,val j⟩))
  refine ⟨v,?_,?_⟩
  · intro p hp
    apply inj
    rw [hv,kill _ (push ι hp),map_zero]
  · intro j
    exact inj ((hv _).trans (val j).symm)

theorem length [DecidableEq I] (tab : Table (Ideal.span (Set.range F)) B U)
    (inj : Function.Injective ι)
    (e : Basis I k (MvPolynomial σ k ⧸ Ideal.span (Set.range (base ι F))))
    (hb : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.map ι (B i)) = e i)
    (φ : R →+* K) :
    Module.finrank K (MvPolynomial σ K ⧸ Ideal.span (Set.range (base φ F))) = Fintype.card I := by
  let J := Ideal.span (Set.range (base φ F))
  let b := fun i => Ideal.Quotient.mk J (base φ B i)
  have li : LinearIndependent K b := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    obtain ⟨v,hz,hv⟩ := dual tab inj e hb i
    have mem : total C (base φ B) c ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.mp ((coordinates J _ _).trans hc)
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
    have h : form (φ ∘ v) (total C (base φ B) c) = 0 := by
      rw [← ha,map_sum]
      exact Finset.sum_eq_zero fun j _ => kill φ v (F j)
        (fun p => hz _ (Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_range_self j)))) (a j)
    simpa [total,C_mul',map_smul,base,natural,hv] using h
  have top : ⊤ ≤ Submodule.span K (Set.range b) := (span (changeTable φ tab)).ge
  exact Module.finrank_eq_card_basis (Basis.mk li top)

theorem preserve (tab : Table (Ideal.span (Set.range F)) B U) (inj : Function.Injective ι)
    (e : Basis I k (MvPolynomial σ k ⧸ Ideal.span (Set.range (base ι F))))
    (hb : ∀ i, Ideal.Quotient.mk _ (MvPolynomial.map ι (B i)) = e i)
    (x : S) (nx : MvPolynomial.map ι x ∉ Ideal.span (Set.range (base ι F))) :
    ∃ a : R, a ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : R →+* L),
      Module.finrank L (MvPolynomial σ L ⧸ Ideal.span (Set.range (base φ F))) = Fintype.card I ∧
      (φ a ≠ 0 → MvPolynomial.map φ x ∉ Ideal.span (Set.range (base φ F))) := by
  classical
  obtain ⟨c,hc⟩ := generates tab x
  have ne : ∃ i, c i ≠ 0 := by
    by_contra! h
    have hx : x ∈ Ideal.span (Set.range F) := by simpa [total,h] using hc
    exact nx (push ι hx)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨v,hz,hv⟩ := dual tab inj e hb i
  have eq : form v x = c i := by
    have z := hz _ hc
    rw [map_sub,sub_eq_zero] at z
    simpa [total,C_mul',map_smul,hv] using z
  refine ⟨c i,hi,fun L _ φ => ⟨length tab inj e hb φ,?_⟩⟩
  intro ha mem
  apply ha
  rw [← eq]
  exact specialize φ v F hz x mem
end
end R6.FibreBasis
