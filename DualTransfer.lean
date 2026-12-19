import MultiplicationTable
namespace R6.DualTransfer
open MvPolynomial
noncomputable section
variable {R K σ : Type} [CommRing R] [CommRing K]
local notation "S" => MvPolynomial σ R

def form (v : (σ →₀ ℕ) → R) : S →ₗ[R] R := Finsupp.linearCombination R v

theorem mono (v : (σ →₀ ℕ) → R) (m : σ →₀ ℕ) (a : R) :
    form v (monomial m a) = a * v m :=
  Finsupp.linearCombination_single R a m

theorem natural (φ : R →+* K) (v : (σ →₀ ℕ) → R) (p : S) :
    form (φ ∘ v) (MvPolynomial.map φ p) = φ (form v p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a => rw [map_monomial,mono,mono,map_mul]; rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]

theorem lift (φ : R →+* K) (L : MvPolynomial σ K →ₗ[K] K)
    (values : ∀ x : S, ∃ r : R, φ r = L (MvPolynomial.map φ x)) :
    ∃ v : (σ →₀ ℕ) → R, ∀ x : S, φ (form v x) = L (MvPolynomial.map φ x) := by
  choose v hv using fun m => values (monomial m 1)
  simp only [map_monomial,map_one] at hv
  refine ⟨v,?_⟩
  intro x
  induction x using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial m a =>
    rw [mono,map_mul,hv,map_monomial,← smul_eq_mul,← map_smul,smul_eq_C_mul,C_mul_monomial,mul_one]

theorem kill (φ : R →+* K) (v : (σ →₀ ℕ) → R) (p : S)
    (h : ∀ x, form v (x*p) = 0) (y : MvPolynomial σ K) :
    form (φ ∘ v) (y * MvPolynomial.map φ p) = 0 := by
  induction y using MvPolynomial.induction_on' with
  | add x y hx hy => rw [add_mul,map_add,hx,hy,add_zero]
  | monomial m a =>
    have z := natural φ v (monomial m 1 * p)
    rw [h,map_zero,map_mul,map_monomial,map_one] at z
    have e : monomial m a = a • (monomial m (1:K)) := by
      rw [smul_eq_C_mul,C_mul_monomial,mul_one]
    rw [e,smul_mul_assoc,map_smul,z,smul_zero]

theorem specialize [Fintype σ] (φ : R →+* K) (v : (σ →₀ ℕ) → R) (f : σ → S)
    (h : ∀ x ∈ Ideal.span (Set.range f), form v x = 0)
    (x : S) (mem : MvPolynomial.map φ x ∈ Ideal.span (Set.range
      (fun i => MvPolynomial.map φ (f i)))) : φ (form v x) = 0 := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
  rw [← natural,← hc,map_sum]
  exact Finset.sum_eq_zero fun i _ => kill φ v (f i)
    (fun y => h _ (Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_range_self i)))) (c i)
end
end R6.DualTransfer
