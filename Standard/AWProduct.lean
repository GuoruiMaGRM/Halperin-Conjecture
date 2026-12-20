import Standard.AWRule
noncomputable section
namespace Standard.Singular.AW
variable {X : TopCat.{0}} {m n : ℕ}

def pair (a : Z X m) (b : Z X n) : Z X (m+n) :=
  ⟨aw a.val b.val,LinearMap.mem_ker.mpr (by
    funext u
    rw [rule,LinearMap.mem_ker.mp a.property,LinearMap.mem_ker.mp b.property]
    simp)⟩

theorem left (u : Co X m) (b : Z X n) (N : ℕ) (e : N=m+n+1) :
    (fun z : C(simplex N,X) => d X m u (part z (m+1) 0)*b.val (part z n (m+1))) ∈ B X N := by
  subst N
  refine ⟨aw u b.val,?_⟩
  funext v
  rw [rule,LinearMap.mem_ker.mp b.property]
  simp

theorem killL (a : Z X m) (b : Z X n) (ha : (R X m).mkQ a = 0) :
    (R X _).mkQ (pair a b) = 0 := by
  have h : a.val ∈ B X m := (Submodule.Quotient.mk_eq_zero (R X m)).mp ha
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change aw a.val b.val ∈ B X (m+n)
  cases m with
  | zero =>
    rw [show a.val = 0 from h,show aw (0 : Co X 0) b.val = 0 by funext z; simp [aw]]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨u,e⟩ := h
    rw [show aw a.val b.val = _ from funext (aw_eq a.val b.val),←e]
    exact left u b _ (by omega)

theorem killR (a : Z X m) (b : Z X n) (hb : (R X n).mkQ b = 0) :
    (R X _).mkQ (pair a b) = 0 := by
  have h : b.val ∈ B X n := (Submodule.Quotient.mk_eq_zero (R X n)).mp hb
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change aw a.val b.val ∈ B X (m+n)
  cases n with
  | zero =>
    rw [show b.val = 0 from h,show aw a.val (0 : Co X 0) = 0 by funext z; simp [aw]]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨u,e⟩ := h
    rw [←e]
    apply (Submodule.smul_mem_iff _ (by simp : (-1:ℚ)^m ≠ 0)).mp
    refine ⟨aw a.val u,?_⟩
    funext z
    erw [rule (m:=m) (n:=k) z a.val u,LinearMap.mem_ker.mp a.property,Pi.smul_apply,aw_eq]
    simp

theorem invariant (a a' : Z X m) (b b' : Z X n)
    (ea : (R X m).mkQ a = (R X m).mkQ a') (eb : (R X n).mkQ b = (R X n).mkQ b') :
    putZ (pair a b) = putZ (pair a' b') := by
  apply congrArg (incS X (m+n))
  trans (R X _).mkQ (pair a' b)
  · rw [← sub_eq_zero,←map_sub,show pair a b - pair a' b = pair (a-a') b by
      apply Subtype.ext;funext u;exact (sub_mul ..).symm]
    exact killL _ _ (by rw [map_sub,ea,sub_self])
  · rw [← sub_eq_zero,←map_sub,show pair a' b - pair a' b' = pair a' (b-b') by
      apply Subtype.ext;funext u;exact (mul_sub ..).symm]
    exact killR _ _ (by rw [map_sub,eb,sub_self])
end Standard.Singular.AW
