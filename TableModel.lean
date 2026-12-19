import CoefficientRing
namespace R6.TableModel
open MvPolynomial MultiplicationTable FreeStep Jacobian CoefficientRing
noncomputable section
variable {k R K σ I : Type} [Field k] [CommRing R] [CommRing K]
local notation "S" => MvPolynomial σ R

def base {ι : Type} (φ : R →+* K) (f : ι → S) (i : ι) := MvPolynomial.map φ (f i)

theorem hom {w : σ → ℕ} {d : ℕ} {p : S} (φ : R →+* K)
    (h : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w (MvPolynomial.map φ p) d := by
  intro m hm
  apply h
  intro z
  exact hm (by rw [coeff_map,z,map_zero])

theorem reflect {w : σ → ℕ} {d : ℕ} {p : S} {φ : R →+* K} (inj : Function.Injective φ)
    (h : IsWeightedHomogeneous w (MvPolynomial.map φ p) d) : IsWeightedHomogeneous w p d := by
  intro m hm
  apply h
  rw [coeff_map]
  exact (map_ne_zero_iff φ inj).mpr hm

theorem degree {w : σ → ℕ} {d : ℤ} {p : S} (φ : R →+* K)
    (h : Bridge.Deg w d p) : Bridge.Deg w d (MvPolynomial.map φ p) := by
  unfold Bridge.Deg at *
  split at h <;> simp only [*,if_true,if_false,map_zero]
  exact hom φ h

theorem reflectDeg {w : σ → ℕ} {d : ℤ} {p : S} {φ : R →+* K} (inj : Function.Injective φ)
    (h : Bridge.Deg w d (MvPolynomial.map φ p)) : Bridge.Deg w d p := by
  unfold Bridge.Deg at *
  split at h <;> simp only [*,if_true,if_false]
  · exact (MvPolynomial.map_injective φ inj) (h.trans (map_zero _).symm)
  · exact reflect inj h

variable [Fintype σ]
theorem rowMap (φ : R →+* K) (y : σ → S) (x : S) :
    MvPolynomial.map φ (row y x) = row (base φ y) (MvPolynomial.map φ x) := by
  simp only [row,base,map_sum,map_mul,pderiv_map]

theorem push (φ : R →+* K) {f : σ → S} {x : S} (h : x ∈ Ideal.span (Set.range f)) :
    MvPolynomial.map φ x ∈ Ideal.span (Set.range (base φ f)) := by
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨base φ c,by simp only [map_sum,map_mul,base]⟩

variable [Fintype I]
local notation "T" => Option (I × σ)
theorem changeTable (φ : R →+* K) {f : σ → S} {b : I → S} {u : T → I → R}
    (tab : Table (Ideal.span (Set.range f)) b u) :
    Table (Ideal.span (Set.range (base φ f))) (base φ b) (fun t i => φ (u t i)) := by
  intro t
  have h := push φ (tab t)
  rw [map_sub,transport,mapped] at h
  exact h

theorem spread (f y : σ → MvPolynomial σ k) (b : I → MvPolynomial σ k)
    (sp : Spans (Ideal.span (Set.range f)) C b)
    (rel : ∀ i, row y (f i) ∈ Ideal.span (Set.range f)) :
    ∃ A : Subalgebra ℤ k, Algebra.FiniteType ℤ A ∧
      ∃ (F Y : σ → MvPolynomial σ A) (B : I → MvPolynomial σ A) (U : T → I → A),
        (∀ i, MvPolynomial.map (inc A) (F i) = f i) ∧
        (∀ i, MvPolynomial.map (inc A) (Y i) = y i) ∧
        (∀ i, MvPolynomial.map (inc A) (B i) = b i) ∧
        Table (Ideal.span (Set.range F)) B U ∧
        ∀ i, row Y (F i) ∈ Ideal.span (Set.range F) := by
  choose u hu using fun t => sp (entry b t)
  choose a ha using fun t => Ideal.mem_span_range_iff_exists_fun.mp (hu t)
  choose z hz using fun i => Ideal.mem_span_range_iff_exists_fun.mp (rel i)
  obtain ⟨A,ft,F,Y,B,U,H,Z,hf,hy,hb,hu',hh,hz'⟩ := gather f y b u a z
  refine ⟨A,ft,F,Y,B,U,hf,hy,hb,?_,?_⟩
  · intro t
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨H t,?_⟩
    apply MvPolynomial.map_injective (inc A) (injective A)
    rw [map_sub,transport,mapped]
    simpa only [map_sum,map_mul,hh,hf,hb,hu'] using ha t
  · intro i
    apply Ideal.mem_span_range_iff_exists_fun.mpr
    refine ⟨Z i,?_⟩
    apply MvPolynomial.map_injective (inc A) (injective A)
    rw [rowMap]
    have e : base (inc A) Y = y := funext hy
    rw [e,hf]
    simp only [map_sum,map_mul,hz',hf,hz]
end
end R6.TableModel
