import LargePrime
import TableModel
import DualTransfer
namespace R6.CoordinateDescent
open MvPolynomial MultiplicationTable TableModel FreeStep
noncomputable section
variable {R k σ I : Type} [CommRing R] [Field k] [Fintype σ] [Fintype I]
local notation "S" => MvPolynomial σ R
variable {F : σ → MvPolynomial σ R} {B : I → MvPolynomial σ R}
    {U : Option (I × σ) → I → R}

theorem restrict (tab : Table (Ideal.span (Set.range F)) B U) (ι : R →+* k)
    (L : MvPolynomial σ k →ₗ[k] k)
    (kill : ∀ p ∈ Ideal.span (Set.range (base ι F)), L p = 0)
    (int : ∀ i, ∃ r, ι r = L (MvPolynomial.map ι (B i))) (x : S) :
    ∃ r, ι r = L (MvPolynomial.map ι x) := by
  choose c hc using int
  obtain ⟨a,ha⟩ := generates tab x
  have e := kill _ (push ι ha)
  rw [map_sub,map_sub,sub_eq_zero] at e
  refine ⟨∑ i, a i*c i,?_⟩
  rw [e,mapped,total,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hc,C_mul',map_smul,smul_eq_mul]

variable [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
theorem detect (tab : Table (Ideal.span (Set.range F)) B U) {ι : R →+* k}
    (inj : Function.Injective ι) (L : MvPolynomial σ k →ₗ[k] k)
    (kill : ∀ p ∈ Ideal.span (Set.range (base ι F)), L p = 0)
    (int : ∀ i, ∃ r, ι r = L (MvPolynomial.map ι (B i))) (x : S)
    (test : ∀ (K : Type) [Field K] (φ : R →+* K), Fintype.card I < ringChar K →
      MvPolynomial.map φ x ∈ Ideal.span (Set.range (base φ F))) :
    L (MvPolynomial.map ι x) = 0 := by
  obtain ⟨v,hv⟩ := DualTransfer.lift ι L (restrict tab ι L kill int)
  have z : ∀ p ∈ Ideal.span (Set.range F), DualTransfer.form v p = 0 := by
    intro p hp
    apply inj
    rw [hv,kill _ (push ι hp),map_zero]
  have zero := LargePrime.detect (Fintype.card I) (x:=DualTransfer.form v x)
    (fun K _ φ lt => DualTransfer.specialize φ v F z x (test K φ lt))
  rw [← hv,zero,map_zero]

theorem descend (tab : Table (Ideal.span (Set.range F)) B U) {ι : R →+* k}
    (inj : Function.Injective ι) {Y : σ → S} {w d : σ → ℕ}
    (hom : ∀ i, IsWeightedHomogeneous w (F i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (s : ℤ) (hs : 0 < s) (deg : ∀ i, Bridge.Deg w ((w i : ℤ)-s) (Y i))
    (rel : ∀ i, Jacobian.row Y (F i) ∈ Ideal.span (Set.range F))
    (L : MvPolynomial σ k →ₗ[k] k)
    (kill : ∀ p ∈ Ideal.span (Set.range (base ι F)), L p = 0)
    (int : ∀ i, ∃ r, ι r = L (MvPolynomial.map ι (B i))) (j : σ) :
    L (MvPolynomial.map ι (Y j)) = 0 := by
  apply detect tab inj L kill int
  intro K field φ lt
  have sp := changeTable φ tab
  have bd := (finrank_le_of_span_eq_top (span sp)).trans_lt lt
  have rows (i) : Jacobian.row (base φ Y) (base φ F i) ∈ Ideal.span (Set.range (base φ F)) := by
    rw [base,← rowMap]
    exact push φ (rel i)
  exact Jacobian.vanish (f:=base φ F) (fun i => TableModel.hom φ (hom i)) wp pos
    (finite sp) bd s hs (base φ Y) (fun i => degree φ (deg i)) rows j
end
end R6.CoordinateDescent
