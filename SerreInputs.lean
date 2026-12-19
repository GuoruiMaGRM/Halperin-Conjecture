import SerreSpaces
namespace R6.SerreInputs
open RationalProfile SerreSpaces SerrePage MeierCollapse TensorProduct
noncomputable section

/-- The multiplicative pages of the specified rational spectral sequence.
No vanishing of differentials, stabilization or edge surjectivity is part of the data. -/
structure Series (T : Theory) (f : Fibration) where
  P : (n : ℕ) → Page ℚ n
  step : ∀ n, Passage (P n) (P (n+1))
  monodromy : Loops f → (T.Q (fibre f)).H → (T.Q (fibre f)).H
  identity : ∀ x, monodromy (identityLoop f) x = x

variable {T : Theory} {f : Fibration} (U : Series T f)

def Orientable : Prop := ∀ l x, U.monodromy l x = x

theorem trivialAction (sc : SimplyConnectedSpace f.base) : Orientable U := by
  letI := sc
  intro l x
  rw [Subsingleton.elim l (identityLoop f),U.identity]

def Collapse : Prop := ∀ n, (U.P n).d = 0
def Onto (T : Theory) (f : Fibration) : Prop := Function.Surjective (T.pull (inclusion f))

/-- The second-page comparison is stated for a fibre known to have even
cohomology. Its commutative ring structure is *derived* from the presentation. -/
abbrev TensorChart (p : Presentation (T.Q (fibre f))) :=
  letI := commRing p
  Meier.Second (T.Q f.base).H (T.Q (fibre f)).G (U.P 0)

def SecondPage (T : Theory) (s : ∀ f, Series T f) :=
  ∀ f, Elliptic T (fibre f) → Orientable (s f) →
    ∀ p : Presentation (T.Q (fibre f)), TensorChart (s f) p

/-- Fix the same comparison on both sides. An arbitrary automorphism of
the second page need not identify restriction to the fibre. -/
def EdgeImage (T : Theory) (s : ∀ f, Series T f) (E2 : SecondPage T s) : Prop :=
  ∀ f (el : Elliptic T (fibre f)) (o : Orientable (s f))
    (p : Presentation (T.Q (fibre f))) (x : (T.Q (fibre f)).H),
    letI := commRing p
    x ∈ Set.range (T.pull (inclusion f)) ↔
      Permanent (s f).step ((E2 f el o p).e (1 ⊗ₜ[ℚ] x))

theorem vanish (ell : Elliptic T (fibre f)) (p : Presentation (T.Q (fibre f)))
    (E2 : TensorChart U p) : Collapse U := by
  letI := commRing p
  letI : Module.Finite ℚ (T.Q (fibre f)).H := ell.2.1
  exact Meier.collapse (P := U.P) U.step E2 p.e p.graded p.ev p.hom p.wp p.pos

theorem survive (ell : Elliptic T (fibre f)) (p : Presentation (T.Q (fibre f)))
    (E2 : TensorChart U p) (z : (U.P 0).E) : Permanent U.step z := by
  letI := commRing p
  letI : Module.Finite ℚ (T.Q (fibre f)).H := ell.2.1
  exact Meier.everyClass (P := U.P) U.step E2 p.e p.graded p.ev p.hom p.wp p.pos z
end
end R6.SerreInputs
