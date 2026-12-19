import Conormal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Ring
namespace R6.Tame
variable {k V K : Type} [Field k] [CommRing V] [Algebra k V] [IsLocalRing V]
  [Field K]
omit [Algebra k V] in
theorem unitAdd {π a : V} (hp : Prime π) (ha : IsUnit a) (z : V) :
    IsUnit (a + π*z) := by
  have h : IsUnit (a+π*z + -(π*z)) := by simpa using ha
  apply (IsLocalRing.isUnit_or_isUnit_of_isUnit_add h).resolve_right
  intro e
  exact hp.not_unit (IsUnit.mul_iff.mp (by simpa using e.neg : IsUnit (π*z))).1

omit [IsLocalRing V] in
theorem transverse (d : Derivation k V V) (π v : V) (m : ℕ) (h : d π = 1) :
    d (π^(m+1)*v) = π^m * (((m+1 : ℕ) : V)*v + π*d v) := by
  rw [d.leibniz,d.leibniz_pow,h,Nat.add_sub_cancel,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,nsmul_eq_mul,pow_succ]
  ring

omit [IsLocalRing V] in
theorem tangent (d : Derivation k V V) (π v : V) (n : ℕ) (h : d π = 0) :
    d (π^n*v) = π^n * d v := by
  rw [d.leibniz,d.leibniz_pow,h,smul_zero,smul_zero,smul_zero,add_zero,smul_eq_mul]

-- Comparison of the two tangent coordinates in the fraction field.
-- m+1 is the ramification index.
theorem positive (ι : V →+* K) (D₀ D₁ : Derivation k V V) {π v b : V} {m : ℕ}
    (prime : Prime π) (unit : IsUnit v) (tame : IsUnit ((m+1 : ℕ) : V))
    (rad : ∃ n : ℕ, π^(m+1)*v ∣ b^n)
    (h₀ : D₀ π = 1) (h₁ : D₁ π = 0)
    {α c : K} (e₀ : ι (D₀ b) = α * ι (D₀ (π^(m+1)*v)))
    (e₁ : ι (D₁ b) = α * ι (D₁ (π^(m+1)*v)) + c) :
    ∃ z : V, c = ι (π*z) := by
  obtain ⟨n,hn⟩ := rad
  have div := prime.dvd_of_dvd_pow (dvd_trans (dvd_mul_of_dvd_left
    (dvd_pow_self π (Nat.succ_ne_zero m)) v) hn)
  obtain ⟨w,rfl⟩ := div
  let a := ((m+1 : ℕ) : V)*v + π*D₀ v
  have ua : IsUnit a := unitAdd prime (tame.mul unit) _
  obtain ⟨r,hr⟩ := ua.exists_right_inv
  rw [transverse _ _ _ _ h₀, map_mul ι, ← mul_assoc] at e₀
  have reg : α * ι (π^m) = ι (D₀ (π*w) * r) := by
    rw [map_mul ι, e₀, mul_assoc (α * _), ← map_mul, hr, map_one, mul_one]
  rw [tangent _ _ _ _ h₁,D₁.leibniz,h₁,smul_zero,add_zero,smul_eq_mul,
    pow_succ,mul_assoc,map_mul ι (π^m),← mul_assoc,reg,← map_mul ι] at e₁
  refine ⟨D₁ w - (D₀ (π*w) * r)*D₁ v,?_⟩
  rw [mul_sub, map_sub, e₁, mul_left_comm (D₀ _ * r), add_comm,add_sub_cancel_right]

omit [Algebra k V] [IsLocalRing V] in
theorem powerQuotient (ι : V →+* K) {π v : V} (unit : IsUnit v)
    {c : K} (pos : ∃ z, c = ι (π*z)) {e n : ℕ} (le : e ≤ n) :
    ∃ y, c^n = ι (π^e*v) * ι y := by
  obtain ⟨z,rfl⟩ := pos
  obtain ⟨r,hr⟩ := unit.exists_right_inv
  refine ⟨r * (π^(n-e)*z^n),?_⟩
  rw [← map_pow, ← map_mul, mul_pow, mul_assoc,← mul_assoc v,hr,one_mul,
    ← mul_assoc,← pow_add,Nat.add_sub_of_le le]
end R6.Tame
