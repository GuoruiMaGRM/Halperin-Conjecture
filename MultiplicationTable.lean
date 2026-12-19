import Jacobian
namespace R6.MultiplicationTable
open MvPolynomial FreeStep
noncomputable section
variable {R K σ I : Type} [CommRing R] [CommRing K] [Fintype I]
local notation "S" => MvPolynomial σ R

def entry (b : I → S) : Option (I × σ) → S
  | none => 1
  | some (i,j) => b i * X j

def Table (J : Ideal S) (b : I → S) (u : Option (I × σ) → I → R) : Prop :=
  ∀ t, entry b t - total C b (u t) ∈ J

variable {J : Ideal (MvPolynomial σ R)} {b : I → MvPolynomial σ R}
  {u : Option (I × σ) → I → R}

theorem coordinates (q : Ideal S) (b : I → S) (c : I → R) :
    Ideal.Quotient.mk q (total C b c) = ∑ i, c i • Ideal.Quotient.mk q (b i) := by
  rw [total,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap,Algebra.smul_def]

theorem span (h : Table J b u) :
    Submodule.span R (Set.range (fun i => Ideal.Quotient.mk J (b i))) = ⊤ := by
  let q := Ideal.Quotient.mk J
  let U := Submodule.span R (Set.range (fun i => q (b i)))
  have inside (t) : q (entry b t) ∈ U :=
    (Submodule.mem_span_range_iff_exists_fun R).mpr
      ⟨u t,(coordinates J b _).symm.trans (Ideal.Quotient.eq.mpr (h t)).symm⟩
  apply top_unique
  intro x dummy
  clear dummy
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change q p ∈ U
  induction p using MvPolynomial.induction_on with
  | C a =>
    have one : (1 : S ⧸ J) ∈ U := by simpa [entry] using inside none
    change Ideal.Quotient.mk J (C a) ∈ U
    rw [← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    simpa only [Algebra.smul_def,mul_one] using U.smul_mem a one
  | add p r hp hr => rw [map_add]; exact U.add_mem hp hr
  | mul_X p j hp =>
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hp
    rw [map_mul,← hc,Finset.sum_mul]
    apply U.sum_mem
    intro i _
    rw [smul_mul_assoc,← map_mul]
    exact U.smul_mem _ (inside (some (i,j)))

theorem generates (h : Table J b u) : Spans J C b := by
  intro x
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show Ideal.Quotient.mk J x ∈ Submodule.span R (Set.range (fun i =>
      Ideal.Quotient.mk J (b i))) by rw [span h]; trivial)
  exact ⟨c,Ideal.Quotient.eq.mp ((coordinates J b c).trans hc).symm⟩

theorem finite (h : Table J b u) : Module.Finite R (S ⧸ J) := by
  constructor
  rw [← span h]
  exact Submodule.fg_span (Set.finite_range _)

omit [Fintype I] in
theorem transport (φ : R →+* K) (b : I → S) (t : Option (I × σ)) :
    MvPolynomial.map φ (entry b t) = entry (fun i => MvPolynomial.map φ (b i)) t := by
  cases t <;> simp [entry]

theorem mapped (φ : R →+* K) (b : I → S) (c : I → R) :
    MvPolynomial.map φ (total C b c) =
      total C (fun i => MvPolynomial.map φ (b i)) (fun i => φ (c i)) := by
  simp only [total,map_sum,map_mul,map_C]
end
end R6.MultiplicationTable
