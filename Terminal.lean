import LocalPass
namespace R6.Terminal
open MvPolynomial
noncomputable section

theorem power {R : Type} [CommRing R] [IsArtinianRing R] (x : R) :
    ∃ n : ℕ, ∃ a : R, x^n = x^(n+1) * a := by
  let J : Ideal R := Ideal.span {x}
  obtain ⟨n,h⟩ := IsArtinian.monotone_stabilizes
    (R:=R) (M:=R) ⟨(J ^ ·), @Ideal.pow_le_pow_right _ _ _⟩
  have e : J ^ n = J ^ (n+1) := h _ (Nat.le_succ n)
  unfold J at e
  rw [Ideal.span_singleton_pow,Ideal.span_singleton_pow] at e
  refine ⟨n,Ideal.mem_span_singleton.mp ?_⟩
  rw [← e]
  exact Ideal.subset_span (Set.mem_singleton _)

variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}

theorem nil {J : Ideal S} (st : Concrete.Stable w J)
    (fin : Module.Finite k (S ⧸ J)) (i : σ) (pos : 0 < w i) : X i ∈ J.radical := by
  letI := IsArtinianRing.of_finite k (S ⧸ J)
  obtain ⟨n,a,e⟩ := power (Ideal.Quotient.mk J (X i))
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_pow,← map_pow,← map_mul,Ideal.Quotient.eq] at e
  have h := st (n • w i) _ e
  have lt : n • w i < (n+1) • w i := by
    simp only [smul_eq_mul,Nat.succ_mul]
    omega
  have hx := isWeightedHomogeneous_X k w i
  rw [map_sub,(hx.pow n).weightedHomogeneousComponent_same,
    Grading.componentMul (hx.pow (n+1)),if_pos lt,sub_zero] at h
  exact ⟨n,h⟩

theorem coordinateNil (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (all : ∀ i, i ∈ O)
    (fin : Module.Finite k (S ⧸ Ideal.span (Set.range f))) :
    ∀ i : σ, X i ∈ (Ideal.ofList (O.map f)).radical := by
  have eq : Ideal.ofList (O.map f) = Ideal.span (Set.range f) := by
    unfold Ideal.ofList
    congr 1
    ext x
    simp [List.mem_map,all,Set.mem_range]
  have st := ParameterRing.stable w (O.map f) (Successive.prev hom O)
  rw [eq] at st ⊢
  exact fun i => nil st fin i (wp i)
end
end R6.Terminal
