import FibreBasis
namespace R6.HilbertPiece
open MvPolynomial Concrete Grading
noncomputable section
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k

theorem scalar (J : Ideal S) (r : k) (x : S) :
    Ideal.Quotient.mk J (C r * x) = r • Ideal.Quotient.mk J x := by
  rw [map_mul,← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap,Algebra.smul_def]

def piece (w : σ → ℕ) (J : Ideal S) (a : ℤ) : Submodule k (S ⧸ J) where
  carrier := {x | grade w J a x}
  zero_mem' := gradeZero J w a
  add_mem' := fun hx hy => Rows.gradeAdd hx hy
  smul_mem' := by
    intro r x hx
    change grade w J a x at hx
    change grade w J a (r • x)
    unfold grade at *
    split at hx
    · rw [hx,smul_zero,if_pos (by assumption)]
    · obtain ⟨p,hp,rfl⟩ := hx
      rw [if_neg (by assumption)]
      exact ⟨C r*p,by simpa using (isWeightedHomogeneous_C w r).mul hp,scalar J r p⟩

variable {w : σ → ℕ} {J : Ideal (MvPolynomial σ k)}
theorem fixed (st : Stable w J) (a : ℤ) {x : S ⧸ J} (hx : x ∈ piece w J a) :
    proj w J a x = x := by
  change grade w J a x at hx
  unfold grade at hx
  split at hx
  · rw [proj,if_pos (by assumption),hx]
  · obtain ⟨p,hp,rfl⟩ := hx
    rw [projMk st a (by omega),hp.weightedHomogeneousComponent_same]

theorem inside (a : ℤ) (x : S ⧸ J) : proj w J a x ∈ piece w J a := by
  change grade w J a _
  unfold grade proj
  split
  · rfl
  · exact ⟨_,weightedHomogeneousComponent_isWeightedHomogeneous _ _,rfl⟩

theorem negative (w : σ → ℕ) (J : Ideal S) {a : ℤ} (h : a < 0) :
    piece w J a = ⊥ := by
  ext x
  change grade w J a x ↔ x = 0
  rw [grade,if_pos h]

variable [Fintype σ]
theorem bounded (wp : ∀ i, 0 < w i) (n : ℕ) :
    Finite {m : σ →₀ ℕ // Finsupp.weight w m = n} := by
  classical
  have bound (m : σ →₀ ℕ) (h : Finsupp.weight w m = n) (i : σ) : m i < n+1 := by
    have le : Finsupp.single i (m i) ≤ m := Finsupp.single_le_iff.mpr le_rfl
    have e := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le le)
    rw [map_add,Finsupp.weight_single,smul_eq_mul,h] at e
    have := Nat.le_mul_of_pos_right (m i) (wp i)
    omega
  exact Finite.of_injective (fun m : {m : σ →₀ ℕ // Finsupp.weight w m = n} =>
    fun i => (⟨m.val i,bound m.val m.property i⟩ : Fin (n+1))) (by
      intro u v h
      exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))

theorem finite (wp : ∀ i, 0 < w i) (J : Ideal S) (n : ℕ) :
    Module.Finite k (piece w J n) := by
  classical
  letI := bounded wp n
  let b := fun m : {m : σ →₀ ℕ // Finsupp.weight w m = n} =>
    Ideal.Quotient.mk J (monomial m.val 1)
  let U := Submodule.span k (Set.range b)
  have inc : piece w J n ≤ U := by
    intro x hx
    change grade w J (n:ℤ) x at hx
    rw [grade,if_neg (by omega),Int.toNat_natCast] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    rw [p.as_sum,map_sum]
    apply U.sum_mem
    intro m hm
    have t := U.smul_mem (coeff m p) (Submodule.subset_span
      (Set.mem_range_self (f:=b) ⟨m,hp (mem_support_iff.mp hm)⟩))
    simpa only [b,← scalar,C_mul_monomial,mul_one] using t
  letI : Module.Finite k U := Module.Finite.span_of_finite k (Set.finite_range b)
  exact Module.Finite.of_injective (Submodule.inclusion inc) (Submodule.inclusion_injective inc)
end
end R6.HilbertPiece
