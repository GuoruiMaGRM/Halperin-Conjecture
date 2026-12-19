import C7Minor
namespace R6.C7
open Matrix Polynomial TwoStep ReducedFibre Canonical
noncomputable section
variable {A B I J : Type} [CommRing A] [IsDomain A] [CommRing B] [Fintype I] {h : B}
theorem solve (φ : A[X] →+* B) (b : I → B)
    (span : ∀ x : B, ∃ u : I → A[X], x = ∑ i, φ (u i)*b i)
    (L : J → B →+ A[X]) (lin : ∀ j c x, L j (φ c*x) = c * L j x)
    (d : ℕ) (a : I → ℕ) (deg : ∀ j i, d*(L j (b i)).natDegree ≤ a i) :
    ∃ s : A[X], s ≠ 0 ∧ d*s.natDegree ≤ ∑ i, a i ∧
      ∀ (x : B) (z : A[X]), (∀ j, z ∣ L j x) →
        ∃ y : B, ∀ j, L j (φ s*x - φ z*y) = 0 := by
  classical
  obtain ⟨T,ft,de,r,c,ns,test⟩ := minor (fun j i => L j (b i))
  let M := Matrix.of (fun i j => L (r i) (b (c j)))
  refine ⟨M.det,ns,?_,?_⟩
  · apply le_trans (minorDeg M d (a ∘ c) (fun i j => deg (r i) (c j)))
    simp only [Function.comp_apply]
    rw [← Finset.sum_image c.injective.injOn]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  intro x z hz
  choose w hw using fun i => hz (r i)
  let v := cramer M w
  let y := ∑ i, φ (v i)*b (c i)
  have good (i : T) : L (r i) (φ M.det*x - φ z*y) = 0 := by
    have e : L (r i) y = M.det * w i := by
      have q := congrFun (mulVec_cramer M w) i
      simp only [y,map_sum,lin]
      simpa only [mulVec,dotProduct,M,of_apply,Pi.smul_apply,smul_eq_mul,
        mul_comm (v _),v] using (show ∑ j, M i j * v j = M.det * w i from q)
    rw [map_sub,lin,lin,e,hw,mul_left_comm,sub_self]
  refine ⟨y,?_⟩
  obtain ⟨u,hu⟩ := span (φ M.det*x - φ z*y)
  have eq (j) : L j (φ M.det*x - φ z*y) = ∑ i, L j (b i)*u i := by
    rw [hu,map_sum]
    exact Finset.sum_congr rfl fun i _ => (lin _ _ _).trans (mul_comm _ _)
  intro j
  rw [eq]
  exact test u (fun i => (eq _).symm.trans (good i)) j

theorem factorX (s : A[X]) (ns : s ≠ 0) :
    ∃ m : ℕ, m ≤ s.natDegree ∧ ∃ v, ¬ X ∣ v ∧ s = X^m*v := by
  induction s using WellFounded.induction (measure Polynomial.natDegree).wf with
  | h s ih =>
    by_cases hs : X ∣ s
    · obtain ⟨y,rfl⟩ := hs
      have ny : y ≠ 0 := fun e => ns (by rw [e,mul_zero])
      obtain ⟨m,le,v,nv,hv⟩ := ih y (show y.natDegree < (X*y).natDegree by
        rw [natDegree_X_mul ny]; omega) ny
      refine ⟨m+1,by rw [natDegree_X_mul ny]; omega,v,nv,?_⟩
      rw [hv,pow_succ',mul_assoc]
    exact ⟨0,Nat.zero_le _,s,hs,by simp⟩

theorem clearMinor (D : Pair B h) (φ : A[X] →+* B) (hx : φ X = h)
    (den : D.U = (Denominator.outside A).map φ)
    (s : A[X]) (ns : s ≠ 0)
    (div : ∀ x : B, ∀ n : ℕ, ∀ u ∈ closure D,
      intoE D x = intoE D h ^ n * u →
      ∃ y : B, intoE D (φ s*x - φ (X^n)*y) = 0) :
    ∃ m, Conductor D m ∧ m ≤ s.natDegree := by
  obtain ⟨m,le,v,nv,rfl⟩ := factorX s ns
  refine ⟨m,?_,le⟩
  intro z hz
  obtain ⟨n,w,hw,ew⟩ := Stage.away (package D ⊥) z
  obtain ⟨⟨x,t⟩,ex⟩ := IsLocalization.surj D.U (⟨w,hw⟩ : D.R)
  have ex' : w * incl D t.val = incl D x := congrArg Subtype.val ex
  change intoE D h ^ n * z = red D w at ew
  have et : intoE D x = intoE D h ^ n * (z * intoE D t.val) := by
    rw [← mul_assoc,ew]
    change red D (incl D x) = red D w * red D (incl D t.val)
    rw [← map_mul,ex']
  obtain ⟨y,ey⟩ := div x n _ ((closure D).mul_mem hz (intoN D t.val).property) et
  simp only [map_sub,sub_eq_zero,map_mul,map_pow,hx,et] at ey
  have eq : intoE D h ^ m * z * intoE D (φ v*t.val) = intoE D y := by
    apply ((ReducedFibre.unit D).pow n).mul_left_cancel
    change intoE D h ^ n * _ = intoE D h ^ n * intoE D y
    rw [← ey,map_mul]
    ring
  have mem : φ v*t.val ∈ D.U := D.U.mul_mem (by rw [den]; exact ⟨v,nv,rfl⟩) t.property
  obtain ⟨u,hu⟩ := (IsLocalization.map_units D.R (⟨_,mem⟩ : D.U)).exists_right_inv
  have inv : intoE D (φ v*t.val) * red D u.val = 1 := by
    change red D _ * _ = _
    rw [← map_mul,show incl D (φ v*t.val) * u.val = 1 from congrArg Subtype.val hu,map_one]
  refine ⟨incl D y * u.val,D.R.mul_mem (algebraMap B D.R y).property u.property,?_⟩
  change intoE D h ^ m * z = _
  rw [map_mul,show red D (incl D y) = _ from eq.symm,mul_assoc,inv,mul_one]
end
end R6.C7
