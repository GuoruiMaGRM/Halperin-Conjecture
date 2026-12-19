import Leibniz
import Start
import Mathlib.Algebra.CharP.Frobenius
noncomputable section
namespace R6.Bridge
open MvPolynomial Weighted Concrete Tower
variable {R : Type} [CommRing R]

theorem contract (F : R →+* R) (s : Start.Split R F) (U : Set R) (x : R)
    (h : F x ∈ Ideal.span (F '' U)) : x ∈ Ideal.span U := by
  let J := Ideal.span U
  let L : Ideal R := {
    carrier := {y | ∀ a, s.P (a*y) ∈ J}
    zero_mem' := by intro a; rw [mul_zero,s.zero]; exact J.zero_mem
    add_mem' := by
      intro y z hy hz a
      rw [mul_add,s.add]
      exact J.add_mem (hy a) (hz a)
    smul_mem' := by
      intro c y hy a
      rw [smul_eq_mul, ← mul_assoc]
      exact hy _ }
  have le : Ideal.span (F '' U) ≤ L := by
    apply Ideal.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩ a
    rw [s.mul]
    exact J.mul_mem_left _ (Ideal.subset_span hg)
  have hh : ∀ a, s.P (a * F x) ∈ J := le h
  simpa only [one_mul,s.left] using hh 1

variable {k σ : Type} [CommRing k] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {f : σ → MvPolynomial σ k} {q : ℕ}

def startStage (w : σ → ℕ) (f : σ → S) (q : ℕ)
    (hom : ∀ i, ∃ b, IsWeightedHomogeneous w (f i) b) : Stage σ :=
  stage w ∅ (Set.range f) q 0 (by simp)
    (by rintro _ ⟨i,rfl⟩; obtain ⟨b,hb⟩ := hom i; exact ⟨b,Nat.zero_le _,hb⟩) f ∅

def Deg (w : σ → ℕ) (a : ℤ) (x : S) : Prop :=
  if a < 0 then x = 0 else IsWeightedHomogeneous w x a.toNat

theorem initial (hom : ∀ i, ∃ b, IsWeightedHomogeneous w (f i) b)
    (F : S →+* S) (power : ∀ x, F x = x^q) (split : Start.Split S F) (hq : 0 < q)
    (s : ℤ) (hs : 0 < s)
    (D : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (nz : D ≠ 0) (y : σ → S) (deg : ∀ i, Deg w ((w i : ℤ)-s) (y i))
    (hy : ∀ i, Ideal.Quotient.mk (Ideal.span (Set.range f)) (y i) =
      D (Ideal.Quotient.mk (Ideal.span (Set.range f)) (X i))) :
    Good (startStage w f q hom) (fun i => (w i : ℤ)) q := by
  let L := trunc (Ideal.span (∅ : Set S)) (Set.range f) q
  let A := startStage w f q hom
  let v := fun i => Ideal.Quotient.mk L (F (y i))
  have leq : L = Ideal.span (F '' Set.range f) := by
    have fe : (fun x : S => x^q) = ⇑F := funext fun x => (power x).symm
    simp only [L,trunc,Ideal.span_empty,sup_eq_right.mpr bot_le,fe]
  have st : Stable w L := by
    apply stableTrunc (d := 0) (by simp)
    rintro _ ⟨i,rfl⟩
    obtain ⟨b,hb⟩ := hom i
    exact ⟨b,Nat.zero_le _,hb⟩
  have hv : ¬ ∀ i, v i = 0 := by
    intro all
    apply Leibniz.nonzeroColumn _ D nz y hy
    intro i
    apply contract F split
    rw [← leq]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (all i)
  have liftdeg : ∀ i, A.proj ((q : ℤ)*w i-(q : ℤ)*s) (v i) = v i := by
    intro i
    change proj w L _ (v i) = v i
    rw [← Int.mul_sub]
    have hi := deg i
    unfold Deg at hi
    split at hi
    · rename_i neg
      have lt := Int.mul_neg_of_pos_of_neg (show 0 < (q : ℤ) by omega) neg
      simp [proj,lt,v,hi]
    · rename_i nn
      have he : 0 ≤ (q : ℤ)*((w i : ℤ)-s) := Int.mul_nonneg (by omega) (by omega)
      unfold v
      rw [power, projMk st _ he]
      have gh := hi.pow q
      have hh : ((q : ℤ)*((w i : ℤ)-s)).toNat = q * ((w i : ℤ)-s).toNat := by
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg he, Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
      rw [hh]
      rw [show q * ((w i : ℤ)-s).toNat = q • ((w i : ℤ)-s).toNat from rfl,
        gh.weightedHomogeneousComponent_same]
  have lifts := fun i => A.lift _ _ (liftdeg i)
  refine ⟨(q : ℤ)*s,v,fun i => Classical.choose (lifts i),
    Int.mul_pos (by omega) hs,hv,liftdeg,fun i => (Classical.choose_spec (lifts i)).1,
    fun i => (Classical.choose_spec (lifts i)).2,?_,?_⟩
  · intro i
    change pairing L q (f i) v = 0
    have mem := Leibniz.relations _ D y hy (f i) (Ideal.subset_span (Set.mem_range_self i))
    have sub : Ideal.span (Set.range f) ≤ Ideal.comap F L := by
      apply Ideal.span_le.mpr
      intro x hx
      change F x ∈ L
      rw [leq]
      exact Ideal.subset_span ⟨x,hx,rfl⟩
    have h : Ideal.Quotient.mk L (F (∑ j, pderiv j (f i) * y j)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (sub mem)
    simp only [map_sum,map_mul] at h
    simpa only [pairing,v,power,map_pow] using h
  · intro g
    exact False.elim g.property

theorem vanish {N : ℕ} (hom : ∀ i, ∃ b, IsWeightedHomogeneous w (f i) b)
    (C : Chain σ (fun i => (w i : ℤ)) q N) (base : C.stage 0 = startStage w f q hom)
    (tr : ∀ j hj, Tower.Transfer (C.step j hj))
    (p u : ℕ) [Fact p.Prime] [CharP S p] (eq : q = p^u)
    (split : Start.Split S (iterateFrobenius S p u))
    (s : ℤ) (hs : 0 < s)
    (D : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (y : σ → S) (deg : ∀ i, Deg w ((w i : ℤ)-s) (y i))
    (hy : ∀ i, Ideal.Quotient.mk (Ideal.span (Set.range f)) (y i) =
      D (Ideal.Quotient.mk (Ideal.span (Set.range f)) (X i))) : D = 0 := by
  by_contra nz
  apply noStart C tr
  rw [base]
  apply initial hom _ _ split _ s hs D nz y deg hy
  · intro x
    rw [eq,iterateFrobenius_def]
  · rw [eq]
    exact pow_pos (Fact.out : p.Prime).pos _
end R6.Bridge
