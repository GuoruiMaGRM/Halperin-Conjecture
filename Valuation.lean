import Normal
import ParameterLocal
namespace R6.Valuation
open TwoStep ReducedFibre Canonical IsLocalRing
noncomputable section
variable {B : Type} [CommRing B] {h : B} (D : Pair B h) (M : MaximalSpectrum (closure D))

theorem positive : intoV D M h ∈ maximalIdeal (V D M) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (V D M) M.asIdeal _).mpr
    ((ParameterLocal.fibre D M.asIdeal).mp inferInstance)

theorem powers {E V K : Type} [CommRing E] [CommRing V] [Field K]
    [Algebra V K] [IsFractionRing V K]
    (t : V) (b : E) (ρ : E →+* K) (onto : Function.Surjective ρ)
    (agree : ρ b = algebraMap V K t)
    (rep : ∀ y : E, ∃ n : ℕ, ∃ a : V, ρ (y * b ^ n) = algebraMap V K a)
    (z : V) (hz : z ≠ 0) : ∃ n : ℕ, z ∣ t ^ n := by
  have inj := IsFractionRing.injective V K
  obtain ⟨y,hy⟩ := onto (algebraMap V K z)⁻¹
  obtain ⟨n,a,eq⟩ := rep y
  refine ⟨n,a,inj ?_⟩
  rw [map_mul,map_pow,hy,agree] at eq
  rw [map_pow,map_mul,← eq,← mul_assoc,mul_inv_cancel₀ ((map_ne_zero_iff _ inj).mpr hz),one_mul]

theorem dividesPower (z : V D M) (hz : z ≠ 0) : ∃ n : ℕ, z ∣ intoV D M h ^ n := by
  refine powers (intoV D M h) (intoE D h) (projection D M) (Normal.onto D M)
    (agree D M h) ?_ z hz
  letI := invertible D (closure D)
  intro y
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj (parameter D (closure D)) y
  refine ⟨n,algebraMap (closure D) (V D M) a,?_⟩
  have eq : y * intoE D h ^ n = a.val := e
  rw [eq]
  exact restrict D M a

theorem unique : ∃! P : Ideal (V D M), P ≠ ⊥ ∧ P.IsPrime := by
  refine ⟨maximalIdeal _,⟨?_,inferInstance⟩,?_⟩
  · intro e
    have hm := positive D M
    rw [e] at hm
    exact nonzero D M hm
  rintro P ⟨ne,pr⟩
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨n,t,ht⟩ := dividesPower D M z nz
  have mem := pr.mem_of_pow_mem n (show intoV D M h ^ n ∈ P by rw [ht,mul_comm]; exact P.mul_mem_left _ hz)
  let g := algebraMap (closure D) (V D M)
  have max := (ParameterLocal.fibre D (P.comap g)).mpr mem
  have le := Ideal.comap_mono (f:=g) (le_maximalIdeal pr.ne_top)
  have e := max.eq_of_le (Ideal.IsPrime.ne_top inferInstance) le
  exact (IsLocalization.map_comap M.asIdeal.primeCompl (V D M) P).symm.trans
    ((congrArg (Ideal.map g) e).trans (IsLocalization.map_comap M.asIdeal.primeCompl (V D M) _))

theorem dvr [IsNoetherianRing B] [Module.Finite D.R (closure D)] :
    IsDiscreteValuationRing (V D M) := by
  letI := IsLocalization.isNoetherianRing D.U D.R inferInstance
  letI := IsNoetherianRing.of_finite D.R (closure D)
  letI := IsLocalization.isNoetherianRing M.asIdeal.primeCompl (V D M) inferInstance
  have nf : ¬ IsField (V D M) := by
    intro hf
    have hm := positive D M
    rw [isField_iff_maximalIdeal_eq.mp hf] at hm
    exact nonzero D M hm
  have e : IsDiscreteValuationRing (V D M) ↔ IsIntegrallyClosed (V D M) ∧ ∃! P : Ideal (V D M), P ≠ ⊥ ∧ P.IsPrime :=
    (IsDiscreteValuationRing.TFAE (V D M) nf).out 0 3
  exact e.mpr ⟨Normal.closed D M,unique D M⟩

theorem factor [IsNoetherianRing B] [Module.Finite D.R (closure D)] :
    ∃ π v : V D M, ∃ m : ℕ, maximalIdeal (V D M) = Ideal.span {π} ∧
      IsUnit v ∧ intoV D M h = π^(m+1)*v := by
  letI := dvr D M
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (V D M)
  obtain ⟨n,v,e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonzero D M) hπ
  cases n with
  | zero =>
    rw [pow_zero,mul_one] at e
    exact False.elim ((show ¬ IsUnit (intoV D M h) from positive D M) (e.symm ▸ v.isUnit))
  | succ m => exact ⟨π,v,m,hπ.maximalIdeal_eq,v.isUnit,e.trans (mul_comm _ _)⟩

variable [IsNoetherianRing B] [Module.Finite D.R (closure D)]
def index : ℕ := (factor D M).choose_spec.choose_spec.choose + 1

theorem index_pos : 0 < index D M := Nat.succ_pos _

theorem index_eq (π v : V D M) (n : ℕ) (gen : maximalIdeal (V D M) = Ideal.span {π})
    (u : IsUnit v) (eq : intoV D M h = π^n*v) : index D M = n := by
  letI := dvr D M
  obtain ⟨hg,hu,he⟩ := (factor D M).choose_spec.choose_spec.choose_spec
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := u
  refine IsDiscreteValuationRing.unit_mul_pow_congr_pow (R:=V D M)
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hg)
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr gen) a b (index D M) n ?_
  rw [ha,hb,mul_comm,mul_comm v,← eq]
  exact he.symm
end
end R6.Valuation
