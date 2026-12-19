import Patch
namespace R6.Components
variable {E : Type} [CommRing E] [IsArtinianRing E]

theorem divide {K : Type} [Field K] (ρ : E →+* K) {x y : K}
    (hx : x ∈ ρ.range) (hy : y ∈ ρ.range) (nz : y ≠ 0) : x/y ∈ ρ.range := by
  obtain ⟨z,hz⟩ := (IsArtinianRing.isField_of_isDomain ρ.range).mul_inv_cancel
    (show (⟨y,hy⟩ : ρ.range) ≠ 0 from fun e => nz (congrArg Subtype.val e))
  have eq : y * (z : K) = 1 := congrArg Subtype.val hz
  rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right eq]
  exact ρ.range.mul_mem hx z.property

theorem onto {K V : Type} [Field K] [CommRing V] [Algebra V K]
    (W : Submonoid V) [IsLocalization W K] (N : Subring E) (M : MaximalSpectrum N)
    [Algebra N V] [IsLocalization.AtPrime V M.asIdeal] (ρ : E →+* K)
    (compat : ∀ z : N, ρ z = algebraMap V K (algebraMap N V z)) :
    Function.Surjective ρ := by
  have incl (y : V) : algebraMap V K y ∈ ρ.range := by
    obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj M.asIdeal.primeCompl y
    have nz := ((IsLocalization.map_units V s).map (algebraMap V K)).ne_zero
    have eq := congrArg (algebraMap V K) e
    rw [map_mul] at eq
    rw [(eq_div_iff nz).mpr eq]
    exact divide ρ ⟨a,compat a⟩ ⟨s.val,compat s.val⟩ nz
  intro x
  obtain ⟨⟨a,s⟩,e⟩ := IsLocalization.surj W x
  have nz := (IsLocalization.map_units K s).ne_zero
  rw [(eq_div_iff nz).mpr e]
  exact divide ρ (incl _) (incl _) nz

theorem split {I : Type} {K : I → Type} [∀ i, Field (K i)] (ρ : ∀ i, E →+* K i)
    (onto : ∀ i, Function.Surjective (ρ i)) (sep : ∀ x, (∀ i, ρ i x = 0) → x = 0) :
    ∃ d : ℕ, ∃ pick : Fin d → I, Function.Bijective (fun x : E => fun j => ρ (pick j) x) := by
  classical
  let f : I → Ideal E := fun i => RingHom.ker (ρ i)
  have max (i : I) : (f i).IsMaximal :=
    (IsArtinianRing.isPrime_iff_isMaximal _).mp (RingHom.ker_isPrime (ρ i))
  have fin : (Set.range f).Finite :=
    (IsArtinianRing.setOf_isMaximal_finite E).subset (by rintro _ ⟨i,rfl⟩; exact max i)
  letI := fin.to_subtype
  obtain ⟨d,⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range f)
  choose pick hp using fun j : Fin d => (e.symm j).property
  refine ⟨d,pick,?_,?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply sep
    intro i
    let j := e ⟨f i,i,rfl⟩
    have eq : f (pick j) = f i := by rw [hp]; simp [j]
    change x-y ∈ f i
    rw [← eq]
    exact RingHom.mem_ker.mpr (by rw [map_sub,sub_eq_zero]; exact congrFun h j)
  · intro b
    choose a ha using fun j => onto (pick j) (b j)
    have cop : Pairwise fun i j => IsCoprime (f (pick i)) (f (pick j)) := by
      intro i j ne
      apply Ideal.isCoprime_iff_sup_eq.mpr
      apply (max _).coprime_of_ne (max _)
      rw [hp,hp]
      exact fun h => ne (e.symm.injective (Subtype.ext h))
    obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective cop (fun j => Ideal.Quotient.mk _ (a j))
    refine ⟨x,funext fun j => ?_⟩
    have h : x - a j ∈ f (pick j) := Ideal.Quotient.eq.mp (hx j)
    have eq := RingHom.mem_ker.mp (show x - a j ∈ RingHom.ker (ρ (pick j)) from h)
    rw [map_sub,ha,sub_eq_zero] at eq
    exact eq
end R6.Components
