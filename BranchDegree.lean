import ResidueDegree
namespace R6.BranchDegree
open BranchRank Polynomial IsLocalRing
noncomputable section
variable {R V A : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V]
    [CommRing A] [IsDomain A] {n : ℕ}

def Realizes (ψ : R →+* V) (d : ℕ) : Prop :=
  ∃ φ : FractionRing R →+* FractionRing V,
    (∀ r, φ (algebraMap R (FractionRing R) r) = algebraMap V (FractionRing V) (ψ r)) ∧
    letI := φ.toAlgebra
    Module.Finite (FractionRing R) (FractionRing V) ∧
      Module.finrank (FractionRing R) (FractionRing V) = d

theorem split (ψ : R →+* V) (inj : Function.Injective ψ) (lim : Bound ψ n) :
    ∃ d, Realizes ψ d ∧ Bound ψ d ∧ d ≤ n := by
  let q := algebraMap V (FractionRing V)
  have iq : Function.Injective q := IsFractionRing.injective V _
  let g := q.comp ψ
  have ig : Function.Injective g := iq.comp inj
  let φ := IsFractionRing.lift (K:=FractionRing R) ig
  letI := φ.toAlgebra
  letI := g.toAlgebra
  have eq (r) : φ (algebraMap R (FractionRing R) r) = q (ψ r) :=
    IsFractionRing.lift_algebraMap ig r
  letI : IsScalarTower R (FractionRing R) (FractionRing V) :=
    IsScalarTower.of_algebraMap_eq fun r => (eq r).symm
  have sm (r : R) (x : FractionRing V) : r • x = q (ψ r)*x := Algebra.smul_def _ _
  have upper : Module.Finite (FractionRing R) (FractionRing V) ∧
      1 * Module.finrank (FractionRing R) (FractionRing V) ≤ n := by
    apply ResidueDegree.finite (by decide)
    intro I fi y li
    rw [one_mul]
    have lir := (LinearIndependent.iff_fractionRing R (FractionRing R)).mpr li
    obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors V) y
    have nb : q b.val ≠ 0 := (map_ne_zero_iff q iq).mpr (nonZeroDivisors.ne_zero b.property)
    choose z hz using (show ∀ i, ∃ v, q v = q b.val*y i from fun i => by
      rw [← show (b.val : V) • y i = q b.val*y i from Algebra.smul_def _ _]
      exact hb i)
    apply lim I z
    intro c h
    apply Fintype.linearIndependent_iff.mp lir c
    apply mul_left_cancel₀ nb
    rw [mul_zero,Finset.mul_sum]
    have t := congrArg q h
    simp only [map_sum,map_mul,hz,map_zero] at t
    simp only [sm]
    exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _) t
  letI := upper.1
  refine ⟨_,⟨φ,eq,upper.1,rfl⟩,?_,by simpa using upper.2⟩
  intro I fi y hi
  have li : LinearIndependent R (q ∘ y) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    apply hi
    apply iq
    simpa only [map_sum,map_mul,map_zero,Function.comp_apply,sm] using h
  exact ((LinearIndependent.iff_fractionRing R (FractionRing R)).mp li).fintype_card_le_finrank

variable [IsLocalRing V]
theorem injective (ψ : A[X] →+* V) {ρ : A →+* ResidueField V} (inj : Function.Injective ρ)
    (hc : ∀ a, residue V (ψ (C a)) = ρ a) (nx : ψ X ≠ 0)
    (rx : residue V (ψ X) = 0) : Function.Injective ψ := by
  have step (p : A[X]) (h : ψ p = 0) : X ∣ p := by
    apply X_dvd_iff.mpr
    apply inj
    have z := congrArg ((residue V).comp ψ) p.divX_mul_X_add
    simpa only [RingHom.comp_apply,map_add,map_mul,hc,rx,h,map_zero,mul_zero,zero_add] using z
  intro p q eq
  apply sub_eq_zero.mp
  apply RamificationRows.descent ψ nx (fun _ : Unit => 1) _ (fun _ => p-q) _ ()
  · intro c h i
    cases i
    exact step _ (by simpa using h)
  · simp [map_sub,eq]

def Chain (ψ : A[X] →+* V) {ρ : A →+* ResidueField V} (inj : Function.Injective ρ)
    (e n : ℕ) : Prop :=
  ∃ d, Realizes ψ d ∧ ResidueDegree.DegreeBound inj e d ∧ d ≤ n

omit [IsDomain V] in
theorem total {ψ : A[X] →+* V} {ρ : A →+* ResidueField V} {inj : Function.Injective ρ}
    {e : ℕ} (h : Chain ψ inj e n) : ResidueDegree.DegreeBound inj e n := by
  obtain ⟨_,_,hd,le⟩ := h
  exact ⟨hd.1,hd.2.trans le⟩

theorem chain (ψ : A[X] →+* V) {ρ : A →+* ResidueField V} (inj : Function.Injective ρ)
    (hc : ∀ a, residue V (ψ (C a)) = ρ a) {π : V} {e : ℕ}
    (pos : 0 < e) (nx : ψ X ≠ 0) (gen : maximalIdeal V = Ideal.span {π})
    (div : π^e ∣ ψ X) (lim : Bound ψ n) : Chain ψ inj e n := by
  have rx : residue V (ψ X) = 0 := by
    rw [residue_eq_zero_iff,gen,Ideal.mem_span_singleton]
    exact dvd_trans (dvd_pow_self π pos.ne') div
  obtain ⟨d,real,bd,le⟩ := split ψ (injective ψ inj hc nx rx) lim
  exact ⟨d,real,ResidueDegree.bound ψ inj hc pos nx gen div bd,le⟩
end
end R6.BranchDegree
