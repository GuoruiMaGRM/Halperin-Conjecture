import Canonical
import Combined
namespace R6.BranchConstruction
open TwoStep ReducedFibre Canonical Branch BranchPass
noncomputable section
variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {h : B}
variable {n : ℕ}

def Conditions (k : Type) [Field k] [Algebra k B] (D : Pair B h) (g : Fin n → B) : Prop :=
  Module.Finite D.R (closure D) ∧
  ∀ M : MaximalSpectrum (closure D),
    letI := algV D M k
    (∃ π v : V D M, ∃ m : ℕ, IsLocalRing.maximalIdeal (V D M) = Ideal.span {π} ∧
      IsUnit v ∧ ¬ ringChar k ∣ m+1 ∧ intoV D M h = π^(m+1)*v) ∧
    ∃ inj : Function.Injective (LocalBasis.resMap k (fun i => intoV D M (g i))),
      LocalBasis.Separable inj

variable {σ : Type} {p : ℕ} [CharP k p] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
local notation "Q" => (MvPolynomial σ k ⧸ Ideal.ofList P)

set_option maxHeartbeats 380000 in
theorem data (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (g : Fin n → S) (H : Set S) (gen : Ideal.span H = (Ideal.ofList P).radical)
    (proper : Ideal.ofList P ≠ ⊤)
    (ok : Conditions k D (fun i => Ideal.Quotient.mk _ (g i))) :
    Nonempty (Data p P a H) := by
  letI : Nontrivial Q := Ideal.Quotient.nontrivial proper
  letI : CharP Q p := charP_of_injective_ringHom (algebraMap k Q).injective p
  letI := ok.1
  letI := algE D k
  let A := package D (closure D)
  have ram := fun M => (ok.2 M).1
  choose π v m eq uv tame power using ram
  let L : MaximalSpectrum (closure D) → Place k D.E σ (Conormal.image (Stage.model A)) a g :=
    fun M =>
    { V := V D M
      K := K D M
      ringV := inferInstanceAs (CommRing (V D M))
      loc := inferInstanceAs (IsLocalRing (V D M))
      dom := Canonical.domain D M
      fieldK := inferInstanceAs (Field (K D M))
      ext := inferInstanceAs (Algebra (V D M) (K D M))
      alg := algV D M k
      ess := essentiallyFinite D M k
      W := nonZeroDivisors (V D M)
      localize := inferInstanceAs (IsFractionRing (V D M) (K D M))
      ρ := projection D M
      eval := (intoV D M).comp (Ideal.Quotient.mk (Ideal.ofList P))
      agree := fun x => agree D M (Ideal.Quotient.mk _ x)
      base := fun r => agree D M (algebraMap k Q r)
      π := π M
      nonzero := fun z => nonzero D M (by rw [power M,z,zero_pow (Nat.succ_ne_zero _),zero_mul])
      v := v M
      unit := uv M
      m := m M
      tameIndex := tame M
      ram := power M
      maximal := eq M
      residueInj := (ok.2 M).2.choose
      sep := (ok.2 M).2.choose_spec }
  exact ⟨{ T := D.T
           E := D.E
           charT := characteristic D p
           rings := A
           gen := gen
           base := fun _ => rfl
           n := n
           g := g
           branch := L
           algN := fun M => inferInstanceAs (Algebra (closure D) (V D M))
           atPrime := fun (M : MaximalSpectrum (closure D)) => inferInstanceAs (IsLocalization.AtPrime (V D M) M.asIdeal)
           compat := fun M x => restrict D M x }⟩
end
end R6.BranchConstruction
