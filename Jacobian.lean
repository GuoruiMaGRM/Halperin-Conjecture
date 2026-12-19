import MainB
namespace R6.Jacobian
open MvPolynomial Weighted Concrete Tower Bridge
noncomputable section
variable {k σ : Type} [CommRing k] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {f : σ → MvPolynomial σ k} {q : ℕ}

def row (y : σ → S) (x : S) := ∑ i, pderiv i x * y i

theorem initial (hom : ∀ i, ∃ b, IsWeightedHomogeneous w (f i) b)
    (F : S →+* S) (power : ∀ x, F x = x^q) (split : Start.Split S F) (hq : 0 < q)
    (s : ℤ) (hs : 0 < s)
    (y : σ → S) (deg : ∀ i, Deg w ((w i : ℤ)-s) (y i))
    (rel : ∀ i, row y (f i) ∈ Ideal.span (Set.range f))
    (nz : ¬ ∀ i, y i ∈ Ideal.span (Set.range f)) :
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
    apply nz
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
    have mem := rel i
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

end
end R6.Jacobian
namespace R6.Jacobian
open MvPolynomial Bridge Successive
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [CharP k p]
local notation "S" => MvPolynomial σ k
variable {w d : σ → ℕ} {f : σ → MvPolynomial σ k}

theorem vanish (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
    (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f)))
    (lt : Module.finrank k (S ⧸ Ideal.span (Set.range f)) < p)
    (s : ℤ) (hs : 0 < s) (y : σ → S) (deg : ∀ i, Deg w ((w i : ℤ)-s) (y i))
    (rel : ∀ i, row y (f i) ∈ Ideal.span (Set.range f)) :
    ∀ i, y i ∈ Ideal.span (Set.range f) := by
  letI : NeZero p := ⟨(lt_of_le_of_lt (Nat.zero_le _) lt).ne'⟩
  letI := CharP.char_is_prime_of_pos k p
  obtain ⟨O,all,hd,ord,geo⟩ := MainB.admissible hom wp pos fin lt
  obtain ⟨H,u,_,empty,last,_,_,bound,pass⟩ :=
    BranchTheorem.transfer (p:=p) hom wp pos all hd ord fin geo
  obtain ⟨sp⟩ := Splitting.frobeniusSplit (σ:=σ) (k:=k) p u
  have hq := pow_pos (Fact.out : p.Prime).pos u
  by_contra nz
  apply noGood hom pos hq (HomogeneousRegular.regular hom wp pos all hd fin)
    ord bound (fun i => by rw [last]; exact Set.mem_range_self i) pass [] O rfl
  rw [firstEq hom all empty]
  exact initial _ _ (fun x => by rw [iterateFrobenius_def]) sp hq s hs y deg rel nz
end R6.Jacobian
