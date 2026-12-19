import Fibre
namespace R6.ProductSpan
open Algebra KaehlerDifferential Branch MvPolynomial
noncomputable section
variable {k E σ : Type} [Field k] [CommRing E] [Algebra k E] {n : ℕ}
local notation "S" => MvPolynomial σ k
variable {ι : MvPolynomial σ k →+* E} {a : MvPolynomial σ k} {g : Fin n → MvPolynomial σ k}
local notation "P" => MvPolynomial (Option (Fin n)) k

theorem product {d : ℕ} (L : Fin d → Place k E σ ι a g) (inv : IsUnit (ι a))
    (split : Function.Bijective (fun x : E => fun i => (L i).ρ x))
    [Algebra (MvPolynomial (Option (Fin n)) k) E] [IsScalarTower k (MvPolynomial (Option (Fin n)) k) E]
    (coord : ∀ i, algebraMap P E (X i) = Parameters.params (ι a) (fun j => ι (g j)) i) :
    FormallyUnramified P E := by
  letI alg (i : Fin d) : Algebra P (L i).K := ((L i).ρ.comp (algebraMap P E)).toAlgebra
  letI : FormallyUnramified P (∀ i, (L i).K) := by
    apply (FormallyUnramified.pi_iff (fun i => (L i).K)).mpr
    intro i
    apply Fibre.component (L i) inv
    · intro r
      exact congrArg (L i).ρ (IsScalarTower.algebraMap_apply k P E r).symm
    · intro j
      exact congrArg (L i).ρ (coord j)
  let f : E →ₐ[P] (∀ i, (L i).K) :=
    { toFun := fun x i => (L i).ρ x
      map_zero' := funext fun i => map_zero (L i).ρ
      map_one' := funext fun i => map_one (L i).ρ
      map_add' := fun x y => funext fun i => map_add (L i).ρ x y
      map_mul' := fun x y => funext fun i => map_mul (L i).ρ x y
      commutes' := fun _ => rfl }
  exact FormallyUnramified.of_equiv (AlgEquiv.ofBijective f split).symm

theorem expansion {d : ℕ} (L : Fin d → Place k E σ ι a g) (inv : IsUnit (ι a))
    (split : Function.Bijective (fun x : E => fun i => (L i).ρ x))
    (ω : KaehlerDifferential k E) : ∃ (α : E) (c : Fin n → E),
    ω = α • D k E (ι a) + ∑ j, c j • D k E (ι (g j)) := by
  let t := Parameters.params (ι a) (fun j => ι (g j))
  let φ : P →ₐ[k] E := aeval t
  letI : Algebra P E := φ.toRingHom.toAlgebra
  letI : IsScalarTower k P E := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have coord (i : Option (Fin n)) : algebraMap P E (X i) = t i := aeval_X _ _
  letI : FormallyUnramified P E := product L inv split coord
  have mem := (Nakayama.spanOfUnramified (k:=k) (I:=Option (Fin n)) (B:=E)).ge
    (show ω ∈ (⊤ : Submodule E (KaehlerDifferential k E)) from trivial)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp mem
  refine ⟨c none,fun j => c (some j),?_⟩
  rw [Fintype.sum_option] at hc
  simp only [coord] at hc
  exact hc.symm
end
end R6.ProductSpan
