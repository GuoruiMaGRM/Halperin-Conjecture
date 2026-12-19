import HilbertPiece
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
namespace R6.HilbertExact
open MvPolynomial Concrete Grading Cancellation HilbertPiece
noncomputable section
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {J K : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {d : ℕ}

def change (inc : J ≤ K) : (S ⧸ J) →ₗ[k] (S ⧸ K) where
  toFun := Ideal.Quotient.factor inc
  map_add' := map_add _
  map_smul' := by
    intro r x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [RingHom.id_apply,← scalar,Ideal.Quotient.factor_mk]

def down (inc : J ≤ K) (w : σ → ℕ) (a : ℤ) : piece w J a →ₗ[k] piece w K a :=
  (change inc).restrict (gradeMap inc a)

def times (J : Ideal S) (hf : IsWeightedHomogeneous w f d) (a : ℤ) :
    piece w J (a-d) →ₗ[k] piece w J a :=
  (LinearMap.mulLeft k (Ideal.Quotient.mk J f)).restrict (by
    intro x hx
    have h := gradeMul (J:=J) hf (a-d) x hx
    rw [sub_add_cancel] at h
    exact h)

theorem exactness (inc : J ≤ K) (eq : K = plus J f)
    (st : Stable w J) (hf : IsWeightedHomogeneous w f d) (a : ℤ) :
    LinearMap.ker (down inc w a) = LinearMap.range (times J hf a) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    have h : Ideal.Quotient.factor inc x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y,hy⟩ := (kernel inc eq x.val).mp h
    refine ⟨⟨_,inside (w:=w) (a-d) y⟩,Subtype.ext ?_⟩
    change Ideal.Quotient.mk J f * proj w J (a-d) y = x.val
    rw [← projMul st hf,← hy,fixed st a x.property]
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    exact (kernel inc eq _).mpr ⟨y.val,rfl⟩

theorem onto (inc : J ≤ K) (st : Stable w K) (a : ℤ) :
    Function.Surjective (down inc w a) := by
  intro x
  obtain ⟨y,hy,e⟩ := Concrete.lift inc st a x.val (fixed st a x.property)
  exact ⟨⟨y,hy⟩,Subtype.ext e⟩

variable [Fintype σ]
theorem dimensions (wp : ∀ i, 0 < w i) (eq : K = plus J f) (st : Stable w J)
    (hf : IsWeightedHomogeneous w f d) (reg : Reg J f) (n : ℕ) :
    Module.finrank k (piece w K n) + Module.finrank k (piece w J ((n:ℤ)-d)) =
    Module.finrank k (piece w J n) := by
  letI := HilbertPiece.finite wp J n
  have inc : J ≤ K := eq.symm ▸ le_sup_left
  have sk : Stable w K := eq.symm ▸ FreeSpan.stablePlus st hf
  have inj : Function.Injective (times J hf n) :=
    fun _ _ h => Subtype.ext (inject reg (congrArg Subtype.val h))
  have h := (down inc w n).finrank_range_add_finrank_ker
  rw [exactness inc eq st hf,LinearMap.finrank_range_of_inj inj,
    LinearMap.range_eq_top.mpr (onto inc sk n),finrank_top] at h
  exact h

omit [Fintype σ] in
noncomputable def series (w : σ → ℕ) (J : Ideal S) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Module.finrank k (piece w J n) : ℤ)

theorem step (wp : ∀ i, 0 < w i) (eq : K = plus J f) (st : Stable w J)
    (hf : IsWeightedHomogeneous w f d) (reg : Reg J f) :
    series w K = series w J * (1 - PowerSeries.X^d) := by
  apply PowerSeries.ext
  intro n
  have h := dimensions wp eq st hf reg n
  rw [mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow']
  simp only [series,PowerSeries.coeff_mk]
  split
  · rename_i le
    rw [← Int.natCast_sub le] at h
    omega
  · rename_i lt
    rw [negative w J (by omega : (n:ℤ)-d < 0),finrank_bot] at h
    omega
end
end R6.HilbertExact
