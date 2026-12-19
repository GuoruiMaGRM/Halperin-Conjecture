import LocalPass
namespace R6.SmallRing
open MvPolynomial
noncomputable section

theorem reduced {R σ : Type} [CommRing R] [IsReduced R] :
    IsReduced (MvPolynomial σ R) := by
  constructor
  intro x hx
  ext m
  rw [coeff_zero]
  apply IsNilpotent.eq_zero
  rw [← mem_nilradical,nilradical_eq_sInf,Ideal.mem_sInf]
  intro I hI
  letI : I.IsPrime := hI
  have e := (hx.map (MvPolynomial.map (Ideal.Quotient.mk I))).eq_zero
  have he := congrArg (coeff m) e
  rw [coeff_map,coeff_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he

variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k

theorem extend (L : Set σ) (I : Ideal (supported k L)) (rad : I.IsRadical) :
    (I.map (supported k L).val).IsRadical := by
  classical
  let A := supported k L
  let T := A ⧸ I
  let J := I.map A.val
  let q := Ideal.Quotient.mk I
  let r := Ideal.Quotient.mk J
  let v (i : σ) : MvPolynomial σ T :=
    if h : i ∈ L then C (q ⟨X i,X_mem_supported.mpr h⟩) else X i
  let u : k →+* MvPolynomial σ T := C.comp (q.comp (algebraMap k A))
  let F := eval₂Hom u v
  have e (a : A) : F a.val = C (q a) := by
    let g : A →+* MvPolynomial σ T := C.comp q
    have eq : F.comp A.val.toRingHom = g := by
      let b := (supportedEquivMvPolynomial (R:=k) L).symm
      have ec : (F.comp A.val.toRingHom).comp b.toRingHom = g.comp b.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change F (b (C c)).val = C (q (b (C c)))
          rw [show b (C c) = algebraMap k A c from supportedEquivMvPolynomial_symm_C L c]
          exact eval₂Hom_C u v c
        · intro i
          change F (b (X i)).val = C (q (b (X i)))
          rw [show b (X i) = ⟨X i.val,X_mem_supported.mpr i.property⟩ from
            Subtype.ext (supportedEquivMvPolynomial_symm_X L i)]
          change eval₂Hom u v (X i.val) = _
          rw [eval₂Hom_X']
          exact dif_pos i.property
      exact RingHom.ext fun z => by
        obtain ⟨w,rfl⟩ := b.surjective z
        exact RingHom.congr_fun ec w
    exact RingHom.congr_fun eq a
  have sub : J ≤ RingHom.ker F := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change F a.val = 0
    rw [e,show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  let g : T →+* (S ⧸ J) := Ideal.Quotient.lift I (r.comp A.val.toRingHom)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem A.val ha))
  let G := eval₂Hom (R:=T) g (fun i => r (X i))
  have right : G.comp F = r := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change G (eval₂Hom u v (C c)) = _
      rw [eval₂Hom_C]
      exact eval₂Hom_C (R:=T) g _ (q (algebraMap k A c))
    · intro i
      change G (eval₂Hom u v (X i)) = _
      rw [eval₂Hom_X']
      by_cases hi : i ∈ L
      · rw [show v i = _ from dif_pos hi]
        exact eval₂Hom_C (R:=T) g _ _
      · rw [show v i = X i from dif_neg hi]
        exact eval₂Hom_X' (R:=T) g _ i
  letI : IsReduced T := (Ideal.isRadical_iff_quotient_reduced I).mp rad
  letI : IsReduced (MvPolynomial σ T) := reduced
  intro x hx
  obtain ⟨n,hn⟩ := hx
  have nil : IsNilpotent (F x) := ⟨n,by rw [← map_pow]; exact sub hn⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change r x = 0
  rw [← right,RingHom.comp_apply,nil.eq_zero,map_zero]

theorem generators [Fintype σ] (L : Set σ) (P : List S)
    (low : ∀ x ∈ P, ∀ i ∈ x.vars, i ∈ L) :
    ∃ H : Set S, H.Finite ∧ Ideal.span H = (Ideal.ofList P).radical ∧
      ∀ x ∈ H, ∀ i ∈ x.vars, i ∈ L := by
  classical
  let A := supported k L
  let J := Ideal.ofList P
  let I := J.radical.comap A.val
  have rad : I.IsRadical := Ideal.IsRadical.comap _ (Ideal.radical_isRadical J)
  have inc : J ≤ I.map A.val := by
    apply Ideal.span_le.mpr
    intro x hx
    let z : A := ⟨x,mem_supported.mpr (low x hx)⟩
    have hz : z ∈ I := Ideal.le_radical (show x ∈ J from Ideal.subset_span hx)
    exact Ideal.mem_map_of_mem A.val hz
  have eq : I.map A.val = J.radical := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
    exact fun _ hx => extend L I rad (Ideal.radical_mono inc hx)
  letI : IsNoetherianRing A := isNoetherianRing_of_ringEquiv (MvPolynomial L k)
    (supportedEquivMvPolynomial L).symm.toRingEquiv
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  refine ⟨A.val '' (s : Set A),s.finite_toSet.image _,?_,?_⟩
  · rw [← Ideal.map_span,show Ideal.span (s : Set A) = I from hs]
    exact eq
  · rintro _ ⟨z,_,rfl⟩
    exact mem_supported.mp z.property

theorem weight {w : σ → ℕ} {d : ℕ} {f : S} (hf : IsWeightedHomogeneous w f d)
    (i : σ) (hi : i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m,hm,hmi⟩ := (mem_vars i).mp hi
  rw [← hf (mem_support_iff.mp hm)]
  exact Finsupp.le_weight_of_ne_zero (fun j => Nat.zero_le (w j)) (Finsupp.mem_support_iff.mp hmi)
end
end R6.SmallRing
