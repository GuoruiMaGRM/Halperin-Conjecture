import Components
import FractionDeriv
import LocalBasis
noncomputable section
namespace R6.Branch
open MvPolynomial PowerTransfer Conormal KaehlerDifferential
variable {k E T σ : Type} [Field k] [CommRing E] [Algebra k E] [CommRing T]
local notation "S" => MvPolynomial σ k

-- A branch with separable residue extension and a generator of the maximal ideal.
structure Place (k E σ : Type) [Field k] [CommRing E] [Algebra k E]
    (ι : MvPolynomial σ k →+* E) (a : MvPolynomial σ k)
    {n : ℕ} (g : Fin n → MvPolynomial σ k) where
  V : Type
  K : Type
  [ringV : CommRing V]
  [loc : IsLocalRing V]
  [dom : IsDomain V]

  [alg : Algebra k V]
  [ess : Algebra.EssFiniteType k V]
  [fieldK : Field K]
  [ext : Algebra V K]
  W : Submonoid V
  [localize : IsLocalization W K]
  ρ : E →+* K
  eval : MvPolynomial σ k →+* V
  agree : ∀ x, ρ (ι x) = algebraMap V K (eval x)
  base : ∀ r : k, ρ (algebraMap k E r) = algebraMap V K (algebraMap k V r)
  π : V
  nonzero : π ≠ 0
  v : V
  unit : IsUnit v
  m : ℕ
  tameIndex : ¬ ringChar k ∣ m+1
  ram : eval a = π^(m+1)*v
  maximal : IsLocalRing.maximalIdeal V = Ideal.span {π}
  residueInj : Function.Injective (LocalBasis.resMap k (fun j => eval (g j)))
  sep : LocalBasis.Separable residueInj

attribute [instance] Place.ringV Place.loc Place.dom Place.alg Place.ess Place.fieldK Place.ext Place.localize

variable {n : ℕ} {a b : MvPolynomial σ k} {g : Fin n → MvPolynomial σ k}
variable {ι : MvPolynomial σ k →+* E}
abbrev Place.θ (L : Place k E σ ι a g) := algebraMap L.V L.K
theorem primeOfPlace (L : Place k E σ ι a g) : Prime L.π := by
  apply (Ideal.span_singleton_prime L.nonzero).mp
  rw [← L.maximal]
  infer_instance

theorem unitOfIndex (L : Place k E σ ι a g) : IsUnit ((L.m+1 : ℕ) : L.V) := by
  have h : ((L.m+1 : ℕ) : k) ≠ 0 := mt (ringChar.spec k _).mp L.tameIndex
  rw [← map_natCast (algebraMap k L.V)]
  exact (isUnit_iff_ne_zero.mpr h).map _

theorem coefficient (L : Place k E σ ι a g) (α : E) (c : Fin n → E)
    (eq : D k E (ι b) = α • D k E (ι a) + ∑ j, c j • D k E (ι (g j)))
    (rad : ∃ r : ℕ, L.eval a ∣ L.eval b ^ r) (j : Fin n) :
    ∃ z, L.ρ (c j) = L.θ (L.π*z) := by
  obtain ⟨B,hB⟩ := LocalBasis.localBasis (k := k) L.π (fun j => L.eval (g j))
    L.nonzero L.maximal L.residueInj L.sep
  have uniform : D k L.V L.π = B none := hB none
  have other (j : Fin n) : D k L.V (L.eval (g j)) = B (some j) := hB (some j)
  let d := fun j => (B.coord j).compDer (D k L.V)
  have normal : d none L.π = 1 := by
    simpa using FractionDeriv.coordinates B none none L.π uniform
  have tangent : d (some j) L.π = 0 := by
    simpa using FractionDeriv.coordinates B (some j) none L.π uniform
  have zero (i : Fin n) : d none (L.eval (g i)) = 0 := by
    simpa using FractionDeriv.coordinates B none (some i) _ (other i)
  have single (i : Fin n) : d (some j) (L.eval (g i)) = if i = j then 1 else 0 := by
    simpa using FractionDeriv.coordinates B (some j) (some i) _ (other i)
  have compare (i : Option (Fin n)) :
      L.θ (d i (L.eval b)) = L.ρ α * L.θ (d i (L.eval a)) +
        ∑ l, L.ρ (c l) * L.θ (d i (L.eval (g l))) := by
    obtain ⟨ψ,hψ⟩ := FractionDeriv.pull L.W L.ρ L.base (d i)
    have spec (x : S) := hψ _ _ (L.agree x)
    have hh := congrArg ψ eq
    simp only [map_add,map_sum,map_smulₛₗ,spec,smul_eq_mul] at hh
    exact hh
  have h₀ := compare none
  simp only [zero,map_zero,mul_zero,Finset.sum_const_zero,add_zero] at h₀
  have side := compare (some j)
  rw [Finset.sum_eq_single j] at side
  · rw [single,if_pos rfl,map_one,mul_one] at side
    rw [L.ram] at rad h₀ side
    exact Tame.positive L.θ (d none) (d (some j)) (primeOfPlace L) L.unit (unitOfIndex L) rad normal tangent h₀ side
  · intro l _ ne
    rw [single,if_neg ne,map_zero,mul_zero]
  · simp

theorem radical {J : Ideal S} (L : Place k E σ ι a g)
    (kill : ∀ x ∈ J, L.eval x = 0)
    (hb : b ∈ (Cancellation.plus J a).radical) :
    ∃ r : ℕ, L.eval a ∣ L.eval b ^ r := by
  obtain ⟨r,hr⟩ := hb
  obtain ⟨x,hx⟩ := (Cancellation.memPlus _ _ _).mp hr
  have h := kill _ hx
  rw [map_sub,map_pow,map_mul,sub_eq_zero] at h
  exact ⟨r,L.eval x,h⟩

variable {P : List (MvPolynomial σ k)}
variable (A : Model (MvPolynomial σ k ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a))

-- The branches are indexed by every maximal ideal of the subring N.
structure Atlas (g : Fin n → S) where
  branch : MaximalSpectrum A.N → Place k E σ (image A) a g
  [algN : ∀ i, Algebra A.N (branch i).V]
  [atPrime : ∀ i, IsLocalization.AtPrime (branch i).V i.asIdeal]
  compat : ∀ i, ∀ z : A.N, (branch i).ρ z = (branch i).θ (algebraMap A.N (branch i).V z)
  sub : ∀ y ∈ A.R, A.red y ∈ A.N
  inv : IsUnit (image A a)

attribute [instance] Atlas.algN Atlas.atPrime

theorem vanishing (L : Atlas A g) (i : MaximalSpectrum A.N) (x : S)
    (hx : x ∈ Ideal.ofList P) : (L.branch i).eval x = 0 := by
  let B := L.branch i
  have e : algebraMap B.V B.K (B.eval x) = 0 := by
    rw [← B.agree]
    change B.ρ (A.red (A.incl (Ideal.Quotient.mk _ x))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero,map_zero,map_zero]
  rw [← map_zero (algebraMap B.V B.K),IsLocalization.eq_iff_exists B.W B.K] at e
  obtain ⟨w,hw⟩ := e
  have wn : w.val ≠ 0 := fun h => (IsLocalization.map_units B.K w).ne_zero (by rw [h,map_zero])
  rw [mul_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_left wn

theorem awayN (L : Atlas A g) (x : E) : ∃ n : ℕ, image A a ^ n * x ∈ A.N := by
  obtain ⟨n,y,hy,e⟩ := A.away x
  exact ⟨n,e.symm ▸ L.sub y hy⟩

theorem split [IsArtinianRing T] (L : Atlas A g) :
    ∃ d : ℕ, ∃ pick : Fin d → MaximalSpectrum A.N,
      Function.Bijective (fun x : E => fun j => (L.branch (pick j)).ρ x) := by
  letI : IsArtinianRing E := A.onto.isArtinianRing
  apply Components.split (fun i => (L.branch i).ρ)
  · intro i
    exact Components.onto (L.branch i).W A.N i (L.branch i).ρ (L.compat i)
  · intro x hx
    apply Patch.separate A.N x
    intro i
    exact Patch.clear A.N (L.branch i).W i (L.branch i).ρ (L.compat i)
      _ L.inv (awayN A L) x (hx i)

theorem detect (L : Atlas A g) (x : E)
    (localMem : ∀ i, ∃ y, (L.branch i).ρ x = (L.branch i).θ y) : x ∈ A.N := by
  apply Patch.detect A.N
  intro i
  obtain ⟨y,hy⟩ := localMem i
  exact Patch.integral A.N (L.branch i).W i (L.branch i).ρ (L.compat i)
    _ L.inv (awayN A L) x y hy

theorem small (L : Atlas A g) (c : E)
    (pos : ∀ i, ∃ z, (L.branch i).ρ c =
      (L.branch i).θ ((L.branch i).π*z)) : Small A c := by
  obtain ⟨r,hr⟩ := L.inv.exists_right_inv
  have hc := detect A L c (fun i => by obtain ⟨z,hz⟩ := pos i; exact ⟨_,hz⟩)
  obtain ⟨n,hn⟩ := Patch.powers A.N r c hc (fun i => by
    let B := L.branch i
    obtain ⟨y,hy⟩ := Tame.powerQuotient B.θ B.unit (pos i) (le_refl (B.m+1))
    have eq : B.ρ (r*c^(B.m+1)) = B.θ y := by
      rw [map_mul,map_pow,hy,← B.ram,Place.θ,← B.agree,← mul_assoc,← map_mul,
        mul_comm r,hr,map_one,one_mul]
    obtain ⟨s,hs,es⟩ := Patch.integral A.N B.W i B.ρ (L.compat i)
      _ L.inv (awayN A L) _ y eq
    exact ⟨s,hs,B.m+1,es⟩)
  refine ⟨hc,n,r*c^n,hn,?_⟩
  change c^n = image A a * (r*c^n)
  rw [← mul_assoc,hr,one_mul]

theorem expand (L : Atlas A g) (hb : b ∈ (Cancellation.plus (Ideal.ofList P) a).radical)
    (α : E) (c : Fin n → E) (eq : D k E (image A b) =
      α • D k E (image A a) + ∑ j, c j • D k E (image A (g j))) :
    Expansion A b := by
  refine ⟨n,α,c,g,?_,eq⟩
  intro j
  apply small A L
  intro i
  exact coefficient (L.branch i) α c eq (radical _ (vanishing A L i) hb) j

end R6.Branch
