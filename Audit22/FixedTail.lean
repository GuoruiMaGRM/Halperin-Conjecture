import Halperin
set_option Elab.async false
set_option maxHeartbeats 1600000
namespace R6.Reduction
open MvPolynomial PowerTransfer Conormal ReducedRow KaehlerDifferential
noncomputable section
variable {k σ T E : Type} [Field k] [CommRing T] [CommRing E]
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
variable (D : Stage.Rings (MvPolynomial σ k ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a))

theorem keepRows [Algebra k E] {H : Set (MvPolynomial σ k)} (gen : Ideal.span H = (Ideal.ofList P).radical)
    (base : ∀ c : k, image (Stage.model D) (algebraMap k (MvPolynomial σ k) c) = algebraMap k E c)
    (b : (MvPolynomial σ k)) (α : E) {n : ℕ} (c : Fin n → E) (g : Fin n → (MvPolynomial σ k))
    (eq : KaehlerDifferential.D k E (image (Stage.model D) b) =
      α • KaehlerDifferential.D k E (image (Stage.model D) a) +
        ∑ j, c j • KaehlerDifferential.D k E (image (Stage.model D) (g j))) :
    ReducedRow.row (Stage.model D) b - (∑ j, c j • ReducedRow.row (Stage.model D) (g j)) ∈
      Submodule.span E (Set.range fun z : ↥(insert a H) => ReducedRow.row (Stage.model D) z.val) := by
  let Q := (MvPolynomial σ k) ⧸ Ideal.span H
  let f : Q →+* E := Ideal.Quotient.lift (Ideal.span H) (image (Stage.model D))
    (fun x hx => (kernel D x).mpr (gen ▸ hx))
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro e
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [gen]; exact (kernel D x).mp e)
  letI : Algebra Q E := f.toAlgebra
  let W : Submonoid Q := (IsUnit.submonoid E).comap f
  letI : IsLocalization W E :=
    { map_units' := fun y => y.property
      surj' := fun z => by
        obtain ⟨x,s,u,e⟩ := fractions D z
        exact ⟨(Ideal.Quotient.mk _ x,⟨Ideal.Quotient.mk _ s,u⟩),e⟩
      exists_of_eq := fun {_ _} e => ⟨1,by rw [inj e]⟩ }
  exact conormal (image (Stage.model D)) H a W (fun _ => rfl) base b α c g eq
end
end R6.Reduction
namespace R6.BranchPass
open MvPolynomial PowerTransfer ReducedRow Conormal Branch Transition KaehlerDifferential
noncomputable section
variable {k σ : Type} [Field k]
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k} {H : Set (MvPolynomial σ k)} {p : ℕ}
theorem prescribed (X : Data p P a H) (b : (MvPolynomial σ k))
    (hb : b ∈ (Cancellation.plus (Ideal.ofList P) a).radical) :
    ∃ c : (Fin X.n → X.E), (∀ j, PowerTransfer.Small X.A (c j)) ∧
      ReducedRow.row X.A b - (∑ j, c j • ReducedRow.row X.A (X.g j)) ∈
      Submodule.span X.E (Set.range fun z : ↥(insert a H) => ReducedRow.row X.A z.val) := by
  letI : IsArtinianRing X.T := GenericFinite.generic X.rings
  obtain ⟨d,pick,bij⟩ := Branch.split X.A X.charts
  obtain ⟨α,c,h⟩ := ProductSpan.expansion (fun i => X.charts.branch (pick i))
    X.charts.inv bij (D k X.E (image X.A b))
  refine ⟨c,?_,Reduction.keepRows X.rings X.gen X.base b α c X.g h⟩
  intro j
  apply Branch.small X.A X.charts
  intro i
  exact Branch.coefficient (X.charts.branch i) α c h
    (Branch.radical _ (Branch.vanishing X.A X.charts i) hb) j
end
end R6.BranchPass

namespace R6.BranchConstruction
open TwoStep ReducedFibre Canonical Branch BranchPass PowerTransfer ReducedRow
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ]
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
set_option maxHeartbeats 1500000 in
theorem fixedTail (D : Pair ((MvPolynomial σ k) ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (l : List (MvPolynomial σ k)) (tail : StageChoice.FromTail P a l D)
    (ok' : LocalPass.Criterion l D tail)
    (H : Set (MvPolynomial σ k)) (gen : Ideal.span H = (Ideal.ofList P).radical)
    (proper : Ideal.ofList P ≠ ⊤) (b : (MvPolynomial σ k))
    (hb : b ∈ (Cancellation.plus (Ideal.ofList P) a).radical) :
    letI := Normalization.stage tail
    let W := Stage.model (package D (closure D))
    ∃ c : (Fin l.length → D.E), (∀ j, PowerTransfer.Small W (c j)) ∧
      ReducedRow.row W b - (∑ j, c j • ReducedRow.row W (l.get j)) ∈
      Submodule.span D.E (Set.range fun z : ↥(insert a H) => ReducedRow.row W z.val) := by
  let n := l.length
  let g := l.get
  let p := ringChar k
  letI : CharP k p := ringChar.charP k
  have ok := LocalPass.conditions l D tail ok'
  letI : Nontrivial (MvPolynomial σ k ⧸ Ideal.ofList P) := Ideal.Quotient.nontrivial proper
  letI : CharP (MvPolynomial σ k ⧸ Ideal.ofList P) p := charP_of_injective_ringHom (algebraMap k (MvPolynomial σ k ⧸ Ideal.ofList P)).injective p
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
      base := fun r => agree D M (algebraMap k (MvPolynomial σ k ⧸ Ideal.ofList P) r)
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
  let X : Data p P a H :=
         { T := D.T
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
           compat := fun M x => restrict D M x }
  exact BranchPass.prescribed X b hb
end
end R6.BranchConstruction
#print axioms R6.BranchConstruction.fixedTail
