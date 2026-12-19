import RationalProfile
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Category.TopCat.Basic

namespace R6.SerreSpaces
open RationalProfile
noncomputable section

/-- Homotopy lifting for all finite cubes, including the point. -/
def CubeLifting {E B : TopCat.{0}} (p : C(E,B)) : Prop :=
  ∀ (n : ℕ) (u : C((Fin n → unitInterval), E))
    (h : C((Fin n → unitInterval) × unitInterval, B)),
    (∀ x, h (x,0) = p (u x)) →
    ∃ g : C((Fin n → unitInterval) × unitInterval, E),
      (∀ x, g (x,0) = u x) ∧ ∀ z, p (g z) = h z

structure Fibration where
  total : TopCat.{0}
  base : TopCat.{0}
  p : C(total,base)
  b : base
  lift : CubeLifting p
  totalConn : PathConnectedSpace total
  baseConn : PathConnectedSpace base

def fibre (f : Fibration) := TopCat.of {x : f.total // f.p x = f.b}
def inclusion (f : Fibration) : C(fibre f,f.total) := ⟨Subtype.val,continuous_subtype_val⟩

/-- External interpretation of rational invariants on spaces. -/
structure Theory where
  Q : TopCat.{0} → Profile
  pull : ∀ {X Y : TopCat.{0}}, C(X,Y) → (Q Y).H →ₗ[ℚ] (Q X).H
  CW : TopCat.{0} → Prop
  weak : ∀ {Y X : TopCat.{0}}, C(Y,X) → Prop

variable (T : Theory)
def Elliptic (X : TopCat.{0}) : Prop := SimplyConnectedSpace X ∧ FiniteType (T.Q X)

def CWApproximation : Prop :=
  ∀ X : TopCat.{0}, ∃ (Y : TopCat.{0}) (c : C(Y,X)), T.CW Y ∧ T.weak c

def WeakInvariance : Prop :=
  ∀ (Y X : TopCat.{0}) (c : C(Y,X)), T.weak c → SimplyConnectedSpace X →
    SimplyConnectedSpace Y ∧ ∃ d : Change (T.Q X) (T.Q Y), ∀ x, d.cohom x = T.pull c x

def EulerNonnegative : Prop :=
  ∀ X, T.CW X → Elliptic T X → 0 ≤ chi (T.Q X)

def PositiveStructure : Prop :=
  ∀ X, T.CW X → Elliptic T X → 0 < chi (T.Q X) → Nonempty (Presentation (T.Q X))

theorem presentation (cw : CWApproximation T) (weak : WeakInvariance T)
    (nonneg : EulerNonnegative T) (structureThm : PositiveStructure T)
    (X : TopCat.{0}) (ell : Elliptic T X) (ne : chi (T.Q X) ≠ 0) :
    Nonempty (Presentation (T.Q X)) := by
  obtain ⟨Y,c,hy,hc⟩ := cw X
  obtain ⟨sc,d,_⟩ := weak Y X c hc ell.1
  have ey : Elliptic T Y := ⟨sc,finite d ell.2⟩
  have h : chi (T.Q Y) ≠ 0 := (euler d) ▸ ne
  obtain ⟨p⟩ := structureThm Y hy ey (lt_of_le_of_ne (nonneg Y hy ey) (Ne.symm h))
  exact ⟨descend d p⟩

abbrev Loops (f : Fibration) := Path.Homotopic.Quotient f.b f.b
def identityLoop (f : Fibration) : Loops f := Quotient.mk (Path.Homotopic.setoid f.b f.b) (Path.refl f.b)
end
end R6.SerreSpaces
