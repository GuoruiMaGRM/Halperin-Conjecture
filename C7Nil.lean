import C7Power
namespace R6.C7
open TwoStep MvPolynomial LengthSpan
variable {R B T I : Type} [CommRing R] [IsDomain R] [CommRing B] [CommRing T] [Fintype I]
theorem nilLength (φ : R →+* B) (v : B →+* T)
    (unit : ∀ c, c ≠ 0 → IsUnit (v (φ c))) (b : I → B)
    (span : ∀ x : B, ∃ u : I → R, x = ∑ i, φ (u i)*b i)
    (x : B) (nx : IsNilpotent (v x)) : v x ^ Fintype.card I = 0 := by
  classical
  let m := Nat.find nx
  have hm : v x ^ m = 0 := Nat.find_spec nx
  choose u hu using fun i : Fin m => span (x^i.val)
  have li : LinearIndependent R u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have zero : ∑ i, φ (c i)*x^i.val = 0 := by
      simp only [hu,Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have h := congrFun hc j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
      simp only [← Finset.sum_mul,← map_mul,← map_sum,h,map_zero,zero_mul]
    intro i
    by_contra bad
    let s := Finset.univ.filter (fun j => c j ≠ 0)
    have ne : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
    let j := s.min' ne
    have hj := (Finset.mem_filter.mp (s.min'_mem ne)).2
    have h := congrArg (fun z => v z * v x^(m-1-j.val)) zero
    simp only [map_sum,map_mul,map_pow,map_zero,zero_mul,Finset.sum_mul,mul_assoc,← pow_add] at h
    rw [Finset.sum_eq_single j] at h
    · have e := (unit _ hj).mul_left_cancel (h.trans (mul_zero _).symm)
      exact Nat.find_min nx (show j.val + (m-1-j.val) < m by omega) e
    · intro a _ ha
      by_cases ca : c a = 0
      · rw [ca,map_zero,map_zero,zero_mul]
      have ge : j ≤ a := Finset.min'_le s a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ca⟩)
      rw [pow_eq_zero_of_le (show m ≤ a.val + (m-1-j.val) by omega) hm,mul_zero]
    · simp
  have le := (Pi.basisFun R I).card_le_card_of_linearIndependent li
  rw [Fintype.card_fin] at le
  exact pow_eq_zero_of_le le hm

variable {k σ : Type} [Field k]
local notation "Poly" => MvPolynomial σ k
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k} {J : Ideal (MvPolynomial σ k)}
theorem nilStage (w : σ → ℕ) (l : List Poly)
    (hom : ∀ x ∈ P ++ a::l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w x d)
    (eq : Ideal.ofList (P ++ a::l) = J) (fin : Module.Finite k (Poly ⧸ J))
    (D : Pair (Poly ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) {q : ℕ} (le : Module.finrank k (Poly ⧸ J) ≤ q) :
    Kill D.T q := by
  obtain ⟨I,fi,b,count,sp⟩ := LengthSpan.span w P a l hom eq fin
  let f := Ideal.Quotient.mk (Ideal.ofList P)
  let ψ := f.comp (params a l)
  have unit : ∀ c, c ≠ 0 → IsUnit (incl D (ψ c)) := by
    apply GenericFinite.invertPolynomial ((incl D).comp ψ)
    · simp only [RingHom.comp_apply,ψ,params,FreeStep.var]
      exact IsLocalization.Away.algebraMap_isUnit (S:=D.T) (algebraMap (Poly ⧸ Ideal.ofList P) D.R (f a))
    intro s hs
    obtain ⟨φ,built,den⟩ := tail
    obtain ⟨u,inj,hc,hx⟩ := LocalPass.coordinates built
    have iden : φ.comp u = LengthSpan.tail l := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [LengthSpan.tail,hc]
      · intro i
        simp [LengthSpan.tail,hx]
    have mem : ψ s ∈ D.U := by
      rw [den]
      refine ⟨Polynomial.map u s,?_,?_⟩
      · change ¬ Polynomial.X ∣ Polynomial.map u s
        rw [Polynomial.X_dvd_iff,Polynomial.coeff_map]
        exact fun e => hs (Polynomial.X_dvd_iff.mpr (inj (e.trans (map_zero u).symm)))
      change f (FreeStep.extend φ a (Polynomial.map u s)) = f (FreeStep.extend (LengthSpan.tail l) a s)
      rw [← iden]
      congr 1
      clear hs
      induction s using Polynomial.induction_on' with
      | add x y h1 h2 => rw [Polynomial.map_add,map_add,map_add,h1,h2]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
          Polynomial.map_pow,Polynomial.map_X,map_mul,map_mul,FreeStep.const,FreeStep.const,
          map_pow,map_pow,FreeStep.var,FreeStep.var]; rfl
    exact (IsLocalization.map_units D.R (⟨_,mem⟩ : D.U)).map D.R.subtype
  have sp' : ∀ x, ∃ u : I → Polynomial (MvPolynomial (Fin l.length) k), x = ∑ i, ψ (u i)*f (b i) := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨u,hu⟩ := sp z
    refine ⟨u,?_⟩
    simpa only [FreeStep.total,map_sum,map_mul,ψ,f,RingHom.comp_apply] using Ideal.Quotient.eq.mpr hu
  intro z nz
  obtain ⟨n,r,er⟩ := IsLocalization.Away.surj (algebraMap (Poly ⧸ Ideal.ofList P) D.R (f a)) z
  obtain ⟨⟨x,s⟩,ex⟩ := IsLocalization.surj D.U r
  have ex' : (r : D.T) * incl D s.val = incl D x := congrArg Subtype.val ex
  change z * incl D (f a) ^ n = (r : D.T) at er
  have ux : IsUnit (incl D (f a)) := IsLocalization.Away.algebraMap_isUnit (S:=D.T) (algebraMap (Poly ⧸ Ideal.ofList P) D.R (f a))
  have us : IsUnit (incl D s.val) := (IsLocalization.map_units D.R s).map D.R.subtype
  let t := incl D (f a)^n * incl D s.val
  have e : z*t = incl D x := by unfold t; rw [← mul_assoc,er,ex']
  have nil : IsNilpotent (incl D x) := by
    obtain ⟨j,hj⟩ := nz
    exact ⟨j,by rw [← e,mul_pow,hj,zero_mul]⟩
  apply (((ux.pow n).mul us).pow q).mul_right_cancel
  rw [zero_mul,← mul_pow,e]
  exact pow_eq_zero_of_le (count.le.trans le) (nilLength ψ (incl D) unit (f ∘ b) sp' x nil)
end R6.C7
