import HilbertProduct
namespace R6.LengthFormula
open Polynomial HilbertProduct
noncomputable section
variable {σ : Type} [Fintype σ]
def geom (d : σ → ℕ) : Polynomial ℤ := ∏ i, ∑ j ∈ Finset.range (d i), X^j

theorem expand (d : σ → ℕ) :
    (∏ i, (1 - X^(d i) : Polynomial ℤ)) = geom d * (1 - X)^Fintype.card σ := by
  simp only [← geom_sum_mul_neg,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,geom]

theorem value (d : σ → ℕ) : (geom d).eval 1 = ((∏ i, d i : ℕ) : ℤ) := by
  rw [geom,eval_prod]
  simp [eval_finset_sum]

theorem toSeries (d : σ → ℕ) :
    Polynomial.coeToPowerSeries.ringHom (∏ i, (1 - X^(d i) : Polynomial ℤ)) = factors d := by
  simp only [map_prod,map_sub,map_one,map_pow,coeToPowerSeries.ringHom_apply,coe_X,factors]

theorem cancel (H : Polynomial ℤ) (w d : σ → ℕ)
    (eq : (H : PowerSeries ℤ) * factors w = factors d) : H * geom w = geom d := by
  have h : H * ∏ i, (1 - X^(w i) : Polynomial ℤ) = ∏ i, (1 - X^(d i) : Polynomial ℤ) := by
    apply Polynomial.coe_injective ℤ
    change Polynomial.coeToPowerSeries.ringHom (H * ∏ i, (1 - X^(w i) : Polynomial ℤ)) =
      Polynomial.coeToPowerSeries.ringHom (∏ i, (1 - X^(d i) : Polynomial ℤ))
    rw [map_mul,toSeries,toSeries,coeToPowerSeries.ringHom_apply]
    exact eq
  rw [expand,expand,← mul_assoc] at h
  have nz : (1 - X : Polynomial ℤ) ≠ 0 := by
    intro z
    have v := congrArg (eval 0) z
    simp at v
  exact mul_right_cancel₀ (pow_ne_zero _ nz) h

variable {k : Type} [Field k] {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
local notation "S" => MvPolynomial σ k
local notation "A" => (MvPolynomial σ k ⧸ Ideal.span (Set.range f))
variable (hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))
include hom wp pos fin

theorem polynomial :
    ∃ H : Polynomial ℤ, HilbertExact.series w (Ideal.span (Set.range f)) = (H : PowerSeries ℤ) ∧
      H.eval 1 = (Module.finrank k A : ℤ) ∧ H * geom w = geom d := by
  obtain ⟨H,h,v⟩ := HilbertBasis.terminal (stable hom) fin
  exact ⟨H,h,v,cancel H w d (h ▸ formula hom wp pos fin)⟩

theorem length :
    Module.finrank k A * (∏ i, w i) = ∏ i, d i := by
  obtain ⟨H,_,v,h⟩ := polynomial hom wp pos fin
  have t := congrArg (eval 1) h
  rw [eval_mul,v,value,value,← Int.natCast_mul] at t
  exact Int.ofNat_inj.mp t

theorem ratio :
    (Module.finrank k A : ℚ) = (∏ i, (d i : ℚ)) / ∏ i, (w i : ℚ) := by
  have nz : (∏ i, (w i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (wp i).ne'
  apply (eq_div_iff nz).mpr
  exact_mod_cast length hom wp pos fin

theorem vanish {p : ℕ} [CharP k p] (lt : (∏ i, d i) < p * (∏ i, w i))
    (s : ℤ) (hs : 0 < s) (δ : Derivation k A A)
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 := by
  rw [← length hom wp pos fin] at lt
  exact MainB.vanish hom wp pos fin (Nat.lt_of_mul_lt_mul_right lt) s hs δ low
end
end R6.LengthFormula
