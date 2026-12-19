import C7Scale
import C7Solve
namespace R6.C7
open TwoStep ReducedFibre Canonical Polynomial FrobeniusSplit
noncomputable section
variable {A B I : Type} [CommRing A] [IsDomain A] [CommRing B] [Fintype I] {h : B}

omit [IsDomain A] in
theorem coordinates (φ : A[X] →+* B) (b : I → B)
    (span : ∀ x : B, ∃ u : I → A[X], x = ∑ i, φ (u i)*b i)
    (li : ∀ u : I → A[X], ∑ i, φ (u i)*b i = 0 → ∀ i, u i = 0) :
    ∃ f : I → B →+ A[X], (∀ i c x, f i (φ c*x) = c*f i x) ∧
      (∀ x, (∀ i, f i x = 0) → x = 0) ∧
      ∀ x (u : I → A[X]), x = ∑ i, φ (u i)*b i → ∀ i, f i x = u i := by
  choose g hg using span
  have eq (x) (u : I → A[X]) (hx : x = ∑ i, φ (u i)*b i) (i) : g x i = u i := by
    apply sub_eq_zero.mp
    apply li (fun i => g x i-u i) _ i
    simp only [map_sub,sub_mul,Finset.sum_sub_distrib,← hg x,← hx,sub_self]
  let L : I → B →+ A[X] := fun i =>
    { toFun := fun x => g x i
      map_zero' := eq 0 (fun _ => 0) (by simp) i
      map_add' := fun x y => eq (x+y) (fun j => g x j+g y j)
        (by simp only [map_add,add_mul,Finset.sum_add_distrib,← hg x,← hg y]) i }
  refine ⟨L,?_,?_,eq⟩
  · intro i c x
    exact eq _ (fun j => c*g x j) (by simp only [map_mul,mul_assoc,← Finset.mul_sum,← hg x]) i
  · intro x hx
    change ∀ i, g x i = 0 at hx
    exact (hg x).trans (by simp [hx])

-- The auxiliary q absorbs the fixed shift c. It does not enter the exponent in Pass.
-- Each retracted coordinate has degree at most floor(a i / d).
set_option maxHeartbeats 600000 in
theorem frobBound (D : Pair B h) (φ : A[X] →+* B) (hx : φ X = h)
    (den : D.U = (Denominator.outside A).map φ)
    (b : I → B) (d : ℕ) (pos : 0 < d) (a : I → ℕ)
    (span : ∀ x : B, ∃ u : I → A[X], x = ∑ i, φ (u i)*b i)
    (li : ∀ u : I → A[X], ∑ i, φ (u i)*b i = 0 → ∀ i, u i = 0)
    (deg : ∀ i (q : ℕ), ∃ u : I → A[X], b i ^ q = ∑ j, φ (u j)*b j ∧
      ∀ j, d*(u j).natDegree ≤ a i*q)
    {p : ℕ} [Fact p.Prime] [CharP B p] [ExpChar A p] (split : ∀ n, Split A (p^n))
    {r : ℕ} (kill : Kill D.T (p^r)) [Module.Finite D.R (closure D)] :
    ∃ m, Conductor D m ∧ m ≤ ∑ i, a i / d := by
  classical
  letI := characteristic D p
  obtain ⟨M,cl⟩ := PowerTransfer.clearDenominators (Stage.model (package D (closure D)))
  have clear : Conductor D M := cl
  let c := M*p^r
  let m := d*c
  let q := p^(m+r)
  have big : d*c < q := lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right m r))
    (Bounds.growth (Fact.out : p.Prime).two_le (m+r))
  obtain ⟨f,lin,detect,repr⟩ := coordinates φ b span li
  let F := iterateFrobenius B p (m+r)
  let L : I × Probe A q → B →+ A[X] := fun j =>
    { toFun := fun x => j.2.f (f j.1 (h^c * F x))
      map_zero' := by simp
      map_add' := fun x y => by simp only [map_add,mul_add] }
  have eq (j : I × Probe A q) (x : B) : L j x = j.2.f (f j.1 (h^c*x^q)) := rfl
  have linear (j) (u : A[X]) (x : B) : L j (φ u*x) = u*L j x := by
    rw [eq,eq,mul_pow,mul_left_comm,← map_pow,lin,j.2.twist]
  have small (j : I × Probe A q) (i) : d*(L j (b i)).natDegree ≤ a i := by
    obtain ⟨u,hu,de⟩ := deg i q
    rw [eq,← hx,← map_pow,lin,repr _ u hu]
    apply le_trans (Nat.mul_le_mul_left _ (j.2.small _))
    apply roundDown big
    apply le_trans (Nat.mul_le_mul_left _ natDegree_mul_le)
    rw [natDegree_X_pow,Nat.mul_add]
    exact Nat.add_le_add_left (de _) _
  obtain ⟨s,ns,ds,sol⟩ := solve φ b span L linear 1 (fun i => a i / d) (fun j i => by
    rw [one_mul]
    exact (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm]; exact small j i))
  rw [one_mul] at ds
  have div (x : B) (n : ℕ) (z : D.E) (hz : z ∈ closure D)
      (e : intoE D x = intoE D h ^ n * z) :
      ∃ y : B, intoE D (φ s*x - φ (X^n)*y) = 0 := by
    obtain ⟨t,ht⟩ := scaling D kill clear m x n z hz e
    have poss (j : I × Probe A q) : X^n ∣ L j x := by
      rw [eq,show h^c*x^q = (h^n)^q*t from ht,← hx,← map_pow,← map_pow,lin,j.2.twist]
      exact dvd_mul_right _ _
    obtain ⟨y,hy⟩ := sol x (X^n) poss
    refine ⟨y,?_⟩
    let w := φ s*x - φ (X^n)*y
    have zero : h^c * w^q = 0 := by
      apply detect
      intro i
      by_contra bad
      obtain ⟨g,ng⟩ := separate (p:=p) (m+r) (split _) _ bad
      exact ng (hy (i,g))
    have z0 := congrArg (intoE D) zero
    rw [map_mul,map_pow,map_pow,map_zero] at z0
    letI := TwoStep.reduced D
    exact IsNilpotent.eq_zero (show IsNilpotent (intoE D w) from
      ⟨q, ((ReducedFibre.unit D).pow c).mul_left_cancel (z0.trans (mul_zero _).symm)⟩)
  obtain ⟨v,hv,le⟩ := clearMinor D φ hx den s ns div
  exact ⟨v,hv,le.trans ds⟩
end
end R6.C7
