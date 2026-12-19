import MeierCollapse
namespace R6.EvenFibre
open MvPolynomial HilbertPiece MeierDifferential
noncomputable section
variable {k A R : Type} [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]

def pull (e : R ≃ₐ[k] A) (D : Derivation k A A) : Derivation k R R :=
  Derivation.mk' (e.symm.toLinearEquiv.toLinearMap.comp
    (D.toLinearMap.comp e.toLinearEquiv.toLinearMap)) (by
      intro x y
      change e.symm (D (e (x*y))) = x * e.symm (D (e y)) + y * e.symm (D (e x))
      rw [map_mul,D.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
        AlgEquiv.symm_apply_apply,AlgEquiv.symm_apply_apply])

theorem transport {U : ℤ → Submodule k R} {G : ℤ → Submodule k A}
    (e : R ≃ₐ[k] A) (gr : ∀ b x, e x ∈ G b ↔ x ∈ U b) (h : Rigid U) : Rigid G := by
  intro s hs D low
  have z : pull e D = 0 := by
    apply h s hs
    intro b x hx
    apply (gr _ _).mp
    change e (e.symm (D (e x))) ∈ _
    rw [AlgEquiv.apply_symm_apply]
    exact low b _ ((gr b x).mpr hx)
  apply DFunLike.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hz : e.symm (D (e x)) = 0 := DFunLike.congr_fun z x
  apply e.symm.injective
  change e.symm (D (e x)) = e.symm 0
  rw [hz,map_zero]

variable {σ : Type} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
local notation "S" => MvPolynomial σ k
local notation "M" => (MvPolynomial σ k ⧸ Ideal.span (Set.range f))

theorem parity (ev : ∀ i, Even (w i)) (m : σ →₀ ℕ) : Even (Finsupp.weight w m) := by
  induction m using Finsupp.induction with
  | zero => rw [map_zero]; exact Even.zero
  | single_add i a m _ _ ih =>
    rw [map_add,Finsupp.weight_single,smul_eq_mul]
    exact ((ev i).mul_left a).add ih

variable {G : ℤ → Submodule k A}
    (e : (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≃ₐ[k] A) (gr : ∀ b x, e x ∈ G b ↔ x ∈ piece w (Ideal.span (Set.range f)) b)
include e gr

theorem one : (1:A) ∈ G 0 := by
  rw [← map_one e,gr]
  change Concrete.grade w _ 0 _
  rw [Concrete.grade,if_neg (by decide)]
  exact ⟨1,isWeightedHomogeneous_one k w,map_one _⟩

theorem negative (b : ℤ) (hb : b < 0) : G b = ⊥ := by
  apply le_bot_iff.mp
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [gr,HilbertPiece.negative _ _ hb,Submodule.mem_bot] at hy
  rw [hy,map_zero]
  exact Submodule.zero_mem _

theorem evenInduction (ev : ∀ i, Even (w i)) (P : A → Prop)
    (add : ∀ x y, P x → P y → P (x+y))
    (base : ∀ (m : ℕ), Even m → ∀ x ∈ G m, P x) (x : A) : P x := by
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective u
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add]; exact add _ _ hp hq
  | monomial m c =>
    apply base _ (parity ev m)
    rw [gr]
    change Concrete.grade w (Ideal.span (Set.range f)) (Finsupp.weight w m : ℕ) (Ideal.Quotient.mk _ (monomial m c))
    rw [Concrete.grade,if_neg (by omega),Int.toNat_natCast]
    exact ⟨_,isWeightedHomogeneous_monomial w m c rfl,rfl⟩

theorem rigid [Fintype σ] [CharZero k]
    (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i) (fin : Module.Finite k (MvPolynomial σ k ⧸ Ideal.span (Set.range f))) : Rigid G := by
  apply transport e gr
  intro s hs D low
  exact MainA.vanish hom wp pos fin s hs D low
end
end R6.EvenFibre
