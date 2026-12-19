import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.AtPrime
import Mathlib.Tactic.Ring
namespace R6.Patch
variable {E : Type} [CommRing E] (N : Subring E)
-- A local equality in a localization of N can be cleared inside E.
theorem clear {V K : Type} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    (W : Submonoid V) [IsLocalization W K] (M : MaximalSpectrum N)
    [Algebra N V] [IsLocalization.AtPrime V M.asIdeal] (ρ : E →+* K)
    (compat : ∀ z : N, ρ z = algebraMap V K (algebraMap N V z))
    (h : E) (hu : IsUnit h) (away : ∀ x : E, ∃ n : ℕ, h^n*x ∈ N)
    (x : E) (zero : ρ x = 0) :
    ∃ s : N, s ∉ M.asIdeal ∧ (s : E)*x = 0 := by
  obtain ⟨n,hn⟩ := away x
  let z : N := ⟨h^n*x,hn⟩
  have eq : algebraMap V K (algebraMap N V z) = 0 := by
    rw [← compat]
    change ρ (h^n*x) = 0
    rw [map_mul,zero,mul_zero]
  rw [← map_zero (algebraMap V K), IsLocalization.eq_iff_exists W K] at eq
  obtain ⟨w,hw⟩ := eq
  have wn : w.val ≠ 0 := fun e => (IsLocalization.map_units K w).ne_zero (by rw [e,map_zero])
  rw [mul_zero] at hw
  have hz := (mul_eq_zero.mp hw).resolve_left wn
  rw [← map_zero (algebraMap N V), IsLocalization.eq_iff_exists M.asIdeal.primeCompl V] at hz
  obtain ⟨s,hs⟩ := hz
  refine ⟨s.val,s.property, (hu.pow n).mul_right_cancel ?_⟩
  rw [mul_zero] at hs
  rw [zero_mul,mul_assoc,mul_comm x]
  exact congrArg Subtype.val hs

theorem integral {V K : Type} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    (W : Submonoid V) [IsLocalization W K] (M : MaximalSpectrum N)
    [Algebra N V] [IsLocalization.AtPrime V M.asIdeal] (ρ : E →+* K)
    (compat : ∀ z : N, ρ z = algebraMap V K (algebraMap N V z))
    (h : E) (hu : IsUnit h) (away : ∀ x : E, ∃ n : ℕ, h^n*x ∈ N)
    (x : E) (y : V) (eq : ρ x = algebraMap V K y) :
    ∃ s : N, s ∉ M.asIdeal ∧ (s : E)*x ∈ N := by
  obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj M.asIdeal.primeCompl y
  have zero : ρ ((s.val : E)*x-(a : E)) = 0 := by
    rw [map_sub,map_mul,eq,compat,compat,mul_comm,← map_mul,e,sub_self]
  obtain ⟨u,hu',eu⟩ := clear N W M ρ compat h hu away _ zero
  refine ⟨u*s.val, (M.asIdeal.primeCompl.mul_mem hu' s.property), ?_⟩
  rw [mul_sub,sub_eq_zero] at eu
  change (u : E)*s.val*x ∈ N
  rw [mul_assoc,eu]
  exact N.mul_mem u.property a.property

theorem global (J : Ideal N)
    (loc : ∀ M : MaximalSpectrum N, ∃ s : N, s ∉ M.asIdeal ∧ s ∈ J) : (1 : N) ∈ J := by
  by_contra bad
  obtain ⟨M,hm,le⟩ := Ideal.exists_le_maximal J (fun e => bad (e.symm ▸ Submodule.mem_top))
  obtain ⟨s,hs,h⟩ := loc ⟨M,hm⟩
  exact hs (le h)

theorem separate (x : E)
    (loc : ∀ M : MaximalSpectrum N, ∃ s : N, s ∉ M.asIdeal ∧ (s : E)*x = 0) : x = 0 := by
  let J : Ideal N :=
    { carrier := {s | (s : E)*x = 0}
      zero_mem' := zero_mul _
      add_mem' := fun {s t} hs ht => by
        change (s : E)*x = 0 at hs
        change (t : E)*x = 0 at ht
        change ((s : E)+t)*x = 0
        rw [add_mul,hs,ht,zero_add]
      smul_mem' := fun r s hs => by
        change (s : E)*x = 0 at hs
        change (r : E)*s*x = 0
        rw [mul_assoc,hs,mul_zero] }
  have e : (1 : E)*x = 0 := global N J loc
  rwa [one_mul] at e

-- The exponent may vary with the maximal ideal.
theorem powers (x c : E) (hc : c ∈ N)
    (loc : ∀ M : MaximalSpectrum N, ∃ s : N, s ∉ M.asIdeal ∧
      ∃ n : ℕ, (s : E)*(x*c^n) ∈ N) : ∃ n : ℕ, x*c^n ∈ N := by
  let J : Ideal N :=
    { carrier := {s | ∃ n : ℕ, (s : E)*(x*c^n) ∈ N}
      zero_mem' := ⟨0,by change (0 : E)*_ ∈ N; rw [zero_mul]; exact N.zero_mem⟩
      add_mem' := fun {s t} hs ht => by
        obtain ⟨m,hm⟩ := hs
        obtain ⟨n,hn⟩ := ht
        refine ⟨m+n,?_⟩
        change ((s : E)+t)*(x*c^(m+n)) ∈ N
        rw [show ((s : E)+t)*(x*c^(m+n)) =
          s*(x*c^m)*c^n + t*(x*c^n)*c^m by rw [pow_add]; ring]
        exact N.add_mem (N.mul_mem hm (N.pow_mem hc _)) (N.mul_mem hn (N.pow_mem hc _))
      smul_mem' := fun r s hs => by
        obtain ⟨n,hn⟩ := hs
        refine ⟨n,?_⟩
        change (r : E)*s*(x*c^n) ∈ N
        rw [mul_assoc]
        exact N.mul_mem r.property hn }
  obtain ⟨n,hn⟩ := global N J loc
  exact ⟨n,by change (1 : E)*(x*c^n) ∈ N at hn; rwa [one_mul] at hn⟩

theorem detect (x : E)
    (loc : ∀ M : MaximalSpectrum N, ∃ s : N, s ∉ M.asIdeal ∧ (s : E)*x ∈ N) : x ∈ N := by
  obtain ⟨n,hn⟩ := powers N x 1 N.one_mem (fun M => by
    obtain ⟨s,hs,es⟩ := loc M
    exact ⟨s,hs,0,by simpa using es⟩)
  simpa using hn
end R6.Patch
