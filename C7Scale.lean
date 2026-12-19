import C7Stage
import C7Projection
namespace R6.C7
open TwoStep ReducedFibre Canonical
variable {B : Type} [CommRing B] {h : B} (D : Pair B h)
theorem contractPow (x : B) (n : ℕ) (y : D.T) (hy : y ∈ D.R)
    (e : incl D x = incl D h ^ n * y) : h^n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    rw [pow_succ',mul_assoc] at e
    have mem : incl D h ^ n * y ∈ D.R :=
      D.R.mul_mem (D.R.pow_mem (algebraMap B D.R h).property _) hy
    obtain ⟨w,ew⟩ := PowerTransfer.contract (Stage.model (package D ⊥)) x _ mem e
    rw [ew,map_mul] at e
    have unit : IsUnit (incl D h) := IsLocalization.Away.algebraMap_isUnit (S:=D.T) (algebraMap B D.R h)
    rw [pow_succ',ew]
    exact mul_dvd_mul_left _ (ih w (unit.mul_left_cancel e))

theorem scaling {p : ℕ} [Fact p.Prime] [CharP D.T p] {r : ℕ} (kill : Kill D.T (p^r))
    {M : ℕ} (cl : Conductor D M) (m : ℕ) (x : B) (v : ℕ) (z : D.E) (hz : z ∈ closure D)
    (e : intoE D x = intoE D h ^ v * z) :
    (h^v)^(p^(m+r)) ∣ h^(M*p^r) * x^(p^(m+r)) := by
  obtain ⟨w,hw,ew⟩ := cl (z^(p^m)) ((closure D).pow_mem hz _)
  have he : red D ((incl D h)^M * (incl D x)^(p^m)) =
      red D (((incl D h)^v)^(p^m) * w) := by
    change intoE D h ^ M * z^(p^m) = red D w at ew
    simp only [map_mul,map_pow]
    change intoE D h ^ M * intoE D x ^ (p^m) = (intoE D h ^ v)^(p^m)*red D w
    rw [e,mul_pow,mul_left_comm,ew]
  have hc := equal (Stage.model (package D ⊥)) p kill _ _ he
  rw [iterateFrobenius_def,iterateFrobenius_def,mul_pow,mul_pow,← pow_mul,← pow_mul,
    ← pow_mul,← pow_add] at hc
  rw [← pow_mul]
  apply contractPow D _ _ (w^(p^r)) (D.R.pow_mem hw _)
  rw [map_mul,map_pow,map_pow,hc,pow_mul]

theorem roundDown {q a c d b : ℕ} (big : d*c < q) (bound : d*b ≤ d*c + a*q) :
    d*(b/q) ≤ a := by
  by_contra! bad
  have h := Nat.mul_le_mul_right q bad
  have l : (d*(b/q))*q ≤ d*b := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at h
  omega
end R6.C7
