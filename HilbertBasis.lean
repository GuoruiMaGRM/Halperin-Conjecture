import HilbertExact
namespace R6.HilbertBasis
open MvPolynomial Concrete HilbertPiece HilbertExact
noncomputable section
variable {k σ I : Type} [Field k] [Fintype I]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {J : Ideal (MvPolynomial σ k)}
theorem count (st : Stable w J) (b : I → S) (d : I → ℕ)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (d i))
    (e : Basis I k (S ⧸ J)) (eq : ∀ i, Ideal.Quotient.mk J (b i) = e i) (n : ℕ) :
    Module.finrank k (piece w J n) = Fintype.card {i // n = d i} := by
  let U := piece w J n
  let T := {i // n = d i}
  have mem (i : T) : e i.val ∈ U := by
    change grade w J n _
    rw [grade,if_neg (by omega),Int.toNat_natCast]
    exact ⟨b i.val,by have h := hb i.val; rw [← i.property] at h; exact h,eq i.val⟩
  let v := fun i : T => (⟨e i.val,mem i⟩ : U)
  have li : LinearIndependent k v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    apply Fintype.linearIndependent_iff.mp (e.linearIndependent.comp
      (fun i : T => i.val) Subtype.val_injective) c
    simpa only [map_sum,map_smul,map_zero,Submodule.subtype_apply,v,Function.comp_apply]
      using congrArg U.subtype h
  have top : ⊤ ≤ Submodule.span k (Set.range v) := by
    intro x _
    let c := e.repr x.val
    refine (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨fun i => c i.val,?_⟩
    apply Subtype.ext
    change U.subtype _ = x.val
    rw [map_sum]
    have all : Ideal.Quotient.mk J (FreeStep.total C b c) = x.val := by
      rw [MultiplicationTable.coordinates]
      simpa only [eq] using e.sum_repr x.val
    have h := congrArg (proj w J n) all
    rw [fixed st _ x.property,projMk st _ (by omega),Int.toNat_natCast,
      FreeStep.total,map_sum,map_sum] at h
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => n = d i)] at h
    have zero : (∑ i : {i // ¬ n = d i}, Ideal.Quotient.mk J
        (weightedHomogeneousComponent w n (C (c i.val)*b i.val))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have g : IsWeightedHomogeneous w (C (c i.val)*b i.val) (d i.val) := by
        simpa using (isWeightedHomogeneous_C w (c i.val)).mul (hb i.val)
      rw [g.weightedHomogeneousComponent_ne _ i.property,map_zero]
    rw [zero,add_zero] at h
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    have g : IsWeightedHomogeneous w (C (c i.val)*b i.val) n := by
      simpa [i.property] using (isWeightedHomogeneous_C w (c i.val)).mul (hb i.val)
    rw [g.weightedHomogeneousComponent_same,scalar,eq,map_smul]
    rfl
  exact Module.finrank_eq_card_basis (Basis.mk li top)

theorem polynomial (st : Stable w J) (b : I → S) (d : I → ℕ)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (d i))
    (e : Basis I k (S ⧸ J)) (eq : ∀ i, Ideal.Quotient.mk J (b i) = e i) :
    series w J = ((∑ i, Polynomial.X^(d i) : Polynomial ℤ) : PowerSeries ℤ) := by
  apply PowerSeries.ext
  intro n
  rw [series,PowerSeries.coeff_mk,Polynomial.coeff_coe,Polynomial.finset_sum_coeff,
    count st b d hb e eq,Fintype.card_subtype]
  simp only [Polynomial.coeff_X_pow,Finset.sum_boole]

theorem terminal (st : Stable w J) (fin : Module.Finite k (S ⧸ J)) :
    ∃ H : Polynomial ℤ, series w J = (H : PowerSeries ℤ) ∧
      H.eval 1 = (Module.finrank k (S ⧸ J) : ℤ) := by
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
  let E := Basis.mk li top.ge
  refine ⟨∑ i, Polynomial.X^(d i),polynomial st e d he E (fun i => by simp [E,eq]),?_⟩
  rw [Module.finrank_eq_card_basis E]
  rw [Polynomial.eval_finset_sum]
  simp
end
end R6.HilbertBasis
