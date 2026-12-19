import CoordinateDescent
namespace R6.MainA
open MvPolynomial TableModel MultiplicationTable CoefficientRing
noncomputable section
variable {k σ I : Type} [Field k] [Fintype σ] [Fintype I]
local notation "S" => MvPolynomial σ k
variable {w d : σ → ℕ} {f : σ → MvPolynomial σ k}

omit [Fintype σ] in
theorem spanning (J : Ideal S) (e : Basis I k (S ⧸ J)) (b : I → S)
    (hb : ∀ i, Ideal.Quotient.mk J (b i) = e i) : FreeStep.Spans J C b := by
  intro x
  refine ⟨fun i => e.repr (Ideal.Quotient.mk J x) i,Ideal.Quotient.eq.mp ?_⟩
  rw [coordinates]
  simpa only [hb] using (e.sum_repr (Ideal.Quotient.mk J x)).symm

variable [CharZero k]
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f)))

include hom wp pos fin in
theorem rows (s : ℤ) (hs : 0 < s) (y : σ → S)
    (deg : ∀ i, Bridge.Deg w ((w i : ℤ)-s) (y i))
    (rel : ∀ i, Jacobian.row y (f i) ∈ Ideal.span (Set.range f)) :
    ∀ i, y i ∈ Ideal.span (Set.range f) := by
  classical
  let J := Ideal.span (Set.range f)
  let e := Module.finBasis k (S ⧸ J)
  choose b hb using fun i => Ideal.Quotient.mk_surjective (e i)
  obtain ⟨A,ft,F,Y,B,U,hf,hy,hb',tab,r⟩ := spread f y b (spanning J e b hb) rel
  have hf' : base (inc A) F = f := funext hf
  have hF (i) : IsWeightedHomogeneous w (F i) (d i) := by
    apply reflect (injective A)
    rw [hf]
    exact hom i
  have hY (i) : Bridge.Deg w ((w i : ℤ)-s) (Y i) := by
    apply reflectDeg (injective A)
    rw [hy]
    exact deg i
  intro j
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply e.repr.injective
  rw [map_zero]
  ext i
  let L := (e.coord i).comp (Ideal.Quotient.mkₐ k J).toLinearMap
  have hL (p : S) : L p = e.repr (Ideal.Quotient.mk J p) i := rfl
  have kill : ∀ p ∈ Ideal.span (Set.range (base (inc A) F)), L p = 0 := by
    rw [hf']
    intro p hp
    rw [hL,Ideal.Quotient.eq_zero_iff_mem.mpr hp,map_zero,Finsupp.zero_apply]
  have val (l) : ∃ a, inc A a = L (MvPolynomial.map (inc A) (B l)) := by
    refine ⟨if l = i then 1 else 0,?_⟩
    rw [hb',hL,hb,Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  have z := CoordinateDescent.descend tab (injective A) hF wp pos s hs hY r L kill val j
  rw [hy,hL] at z
  exact z

include hom wp pos fin in
theorem vanish (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 := by
  obtain ⟨y,deg,hy⟩ := DivisionTheorem.representatives low
  have mem := rows hom wp pos fin s hs y deg (fun i =>
    Leibniz.relations _ δ y hy (f i) (Ideal.subset_span (Set.mem_range_self i)))
  apply Leibniz.vanish
  intro i
  rw [← hy,Ideal.Quotient.eq_zero_iff_mem]
  exact mem i
end
end R6.MainA
