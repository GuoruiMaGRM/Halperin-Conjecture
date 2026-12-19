import Branch
import Mathlib.RingTheory.Unramified.Pi
namespace R6.Fibre
open Algebra KaehlerDifferential Branch MvPolynomial
noncomputable section
variable {k V A K : Type} [Field k] [CommRing V] [Algebra k V] [IsLocalRing V]
    [Field K] [Algebra V K] [CommRing A] [Algebra A K]
local notation "θ" => algebraMap V K

omit [Algebra k V] [IsLocalRing V] in
theorem fractions (W : Submonoid V) [IsLocalization W K]
    (h : ∀ y : V, D A K (θ y) = 0) : FormallyUnramified A K := by
  constructor
  refine subsingleton_of_forall_eq 0 fun z => ?_
  have mem : z ∈ Submodule.span K (Set.range (D A K)) := by
    rw [span_range_derivation]; trivial
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    obtain ⟨⟨y,s⟩,e⟩ := IsLocalization.surj W x
    change x * θ s.val = θ y at e
    have eq := congrArg (D A K) e
    rw [Derivation.leibniz,h,h,smul_zero,zero_add] at eq
    exact (IsLocalization.map_units K s).smul_eq_zero.mp eq
  | zero => rfl
  | add x y _ _ hx hy => rw [hx,hy,add_zero]
  | smul a x _ hx => rw [hx,smul_zero]

variable [Algebra k K] [Algebra k A] [IsScalarTower k A K] [IsScalarTower k V K]
    [SMulCommClass A V K] {I : Type}

theorem changeParameter (π v : V) (m : ℕ) (t : I → V)
    (prime : Prime π) (unit : IsUnit v) (tame : IsUnit ((m+1 : ℕ) : V))
    (inv : IsUnit (θ (π^(m+1)*v)))
    (B : Basis (Option I) V (KaehlerDifferential k V))
    (hb : ∀ i, D k V (Parameters.params π t i) = B i)
    (dh : D A K (θ (π^(m+1)*v)) = 0) (dt : ∀ i, D A K (θ (t i)) = 0) :
    ∀ y : V, D A K (θ y) = 0 := by
  classical
  let F := KaehlerDifferential.map k A V K
  let d := (B.coord none).compDer (D k V)
  have normal : d π = 1 := by
    simpa using FractionDeriv.coordinates B none none π (hb none)
  have rel : F = (B.coord none).smulRight (F (B none)) := by
    apply B.ext
    rintro (_|i)
    · simp [Basis.coord_apply]
    · have e : F (B (some i)) = 0 := by
        rw [← hb]
        exact (map_D k A V K (t i)).trans (dt i)
      simp [Basis.coord_apply,e]
  have formula (y : V) : D A K (θ y) = θ (d y) • F (B none) := by
    rw [← map_D k A V K]
    change F _ = _
    rw [rel,LinearMap.smulRight_apply]
    rw [← rel]
    exact IsScalarTower.algebraMap_smul K _ _ |>.symm
  rw [formula,Tame.transverse _ _ _ _ normal,map_mul,map_pow] at dh
  rw [map_mul,map_pow,pow_succ] at inv
  have hp := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp inv).1).2
  have hz := ((hp.pow m).mul ((Tame.unitAdd prime (tame.mul unit) (d v)).map θ)).smul_eq_zero.mp dh
  intro y
  rw [formula,hz,smul_zero]

variable {E σ : Type} [CommRing E] [Algebra k E] {n : ℕ}
local notation "S" => MvPolynomial σ k
variable {ι : MvPolynomial σ k →+* E} {a : MvPolynomial σ k} {g : Fin n → MvPolynomial σ k}
local notation "P" => MvPolynomial (Option (Fin n)) k

theorem component (L : Place k E σ ι a g) (inv : IsUnit (ι a))
    [Algebra (MvPolynomial (Option (Fin n)) k) L.K]
    (base : ∀ r : k, algebraMap P L.K (C r) = L.ρ (algebraMap k E r))
    (coord : ∀ i, algebraMap P L.K (X i) =
      L.ρ (Parameters.params (ι a) (fun j => ι (g j)) i)) :
    FormallyUnramified P L.K := by
  letI : Algebra k L.K := (L.ρ.comp (algebraMap k E)).toAlgebra
  letI : IsScalarTower k P L.K := IsScalarTower.of_algebraMap_eq fun x => (base x).symm
  letI : IsScalarTower k L.V L.K := IsScalarTower.of_algebraMap_eq L.base
  obtain ⟨B,hb⟩ := LocalBasis.localBasis (k := k) L.π (fun j => L.eval (g j))
    L.nonzero L.maximal L.residueInj L.sep
  letI : SMulCommClass P L.V L.K := ⟨fun x y z => by simp only [Algebra.smul_def]; exact mul_left_comm _ _ _⟩
  apply fractions L.W
  apply changeParameter L.π L.v L.m (fun j => L.eval (g j)) (primeOfPlace L) L.unit (unitOfIndex L) _ B hb
  · rw [← L.ram,← L.agree]
    exact (show D P L.K (L.ρ (ι a)) = 0 by
      have e := (D P L.K).map_algebraMap (X none)
      rw [coord] at e
      exact e)
  · intro j
    rw [← L.agree]
    have e := (D P L.K).map_algebraMap (X (some j))
    rw [coord] at e
    exact e
  · rw [← L.ram,← L.agree]
    exact inv.map L.ρ
end
end R6.Fibre
