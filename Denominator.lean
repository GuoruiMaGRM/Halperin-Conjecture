import FreeTower
namespace R6.Denominator
noncomputable section
variable {P B : Type} [CommRing P] [IsDomain P] [CommRing B] [Algebra P B]
    [Module.Finite P B] [Module.Free P B]

omit [Module.Finite P B] in
theorem regular {s : P} (hs : s ≠ 0) : algebraMap P B s ∈ nonZeroDivisors B := by
  let b := Module.Free.chooseBasis P B
  intro x eq
  rw [mul_comm,← Algebra.smul_def] at eq
  apply b.ext_elem
  intro i
  have h := congrArg (fun y => b.repr y i) eq
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_zero] at h
  rw [map_zero,Finsupp.zero_apply]
  exact (mul_eq_zero.mp h).resolve_left hs

omit [IsDomain P] in
theorem modulo {t s : P} (ht : Prime t) (hs : ¬ t ∣ s) :
    Ideal.Quotient.mk (Ideal.span {algebraMap P B t}) (algebraMap P B s) ∈
      nonZeroDivisors (B ⧸ Ideal.span {algebraMap P B t}) := by
  classical
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,
    Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,mul_comm]
  rintro ⟨y,hy⟩
  rw [← Algebra.smul_def,← Algebra.smul_def] at hy
  let b := Module.Free.chooseBasis P B
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex P B)
  have div (i : Module.Free.ChooseBasisIndex P B) : t ∣ b.repr x i := by
    have eq := congrArg (fun z => b.repr z i) hy
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at eq
    exact (ht.dvd_or_dvd (show t ∣ s * b.repr x i from ⟨_,eq⟩)).resolve_left hs
  choose c hc using div
  refine ⟨∑ i, c i • b i,?_⟩
  rw [← Algebra.smul_def,Finset.smul_sum]
  exact (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun i _ => by rw [hc,mul_smul])

def outside (A : Type) [CommRing A] [IsDomain A] : Submonoid (Polynomial A) where
  carrier := {s | ¬ Polynomial.X ∣ s}
  one_mem' := Polynomial.prime_X.not_dvd_one
  mul_mem' := fun {_ _} hs ht h => (Polynomial.prime_X.dvd_or_dvd h).elim hs ht

structure Frame (B : Type) [CommRing B] (h : B) (U : Submonoid B) where
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  [alg : Algebra (Polynomial A) B]
  [free : Module.Free (Polynomial A) B]
  [finite : Module.Finite (Polynomial A) B]
  eq : h = algebraMap (Polynomial A) B Polynomial.X
  denominators : U = (outside A).map (algebraMap (Polynomial A) B)

attribute [instance] Frame.ring Frame.dom Frame.alg Frame.free Frame.finite
variable {h : B} {U : Submonoid B} (D : Frame B h U)
include D in
theorem onRing : U ≤ nonZeroDivisors B := by
  rw [D.denominators]
  rintro _ ⟨s,hs,rfl⟩
  exact regular (fun e => hs (e.symm ▸ dvd_zero _))

include D in
theorem onQuotient (s : U) : Ideal.Quotient.mk (Ideal.span {h}) s.val ∈
    nonZeroDivisors (B ⧸ Ideal.span {h}) := by
  obtain ⟨b,hs⟩ := s
  rw [D.denominators] at hs
  obtain ⟨z,hz,eq⟩ := hs
  subst b
  have aux (y : B) (ey : y = algebraMap (Polynomial D.A) B Polynomial.X) :
      Ideal.Quotient.mk (Ideal.span {y}) (algebraMap (Polynomial D.A) B z) ∈
        nonZeroDivisors (B ⧸ Ideal.span {y}) := by
    subst y
    exact modulo Polynomial.prime_X hz
  exact aux h D.eq
end
end R6.Denominator
