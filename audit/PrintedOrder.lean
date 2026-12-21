import Standard.Paper
import Mathlib.Algebra.Equiv.TransferInstance
open Standard R6.SerreSpaces Standard.Filtration

-- Check the tensor order printed in (A.2). Use the ordinary rational
-- scalar action transported along the symmetry of the integer tensor product.
noncomputable section
namespace PrintedOrder
open scoped TensorProduct
variable (X : TopCat.{0}) (x : X)
abbrev GroupAt (i : ℕ) := Additive (HomotopyGroup.Pi (i+2) X x)
abbrev RightPi (i : ℕ) := GroupAt X x i ⊗[ℤ] ℚ
local instance (i : ℕ) : Module ℚ (RightPi X x i) :=
  (TensorProduct.comm ℤ (GroupAt X x i) ℚ).toAddEquiv.module ℚ
def symmetry (i : ℕ) : RightPi X x i ≃ₗ[ℚ] ratPi X x i := by
  let e := (TensorProduct.comm ℤ (GroupAt X x i) ℚ).toAddEquiv
  exact {e with map_smul' := map_rat_smul e}
theorem pureOrder (i : ℕ) (u : GroupAt X x i) (r : ℚ) :
    symmetry X x i (u ⊗ₜ[ℤ] r) = r ⊗ₜ[ℤ] u := rfl
theorem ellipticOrder (sc : SimplyConnectedSpace X) :
    Singular.homEll X ↔ Module.Finite ℚ (DirectSum ℕ (Singular.Homology X)) ∧
      Module.Finite ℚ (DirectSum ℕ (RightPi X x)) := by
  constructor
  · intro h
    exact ⟨(finiteDirect _).mpr h.2.1,(finiteDirect _).mpr
      (transferFinite (fun i => (symmetry X x i).symm) (h.2.2 x))⟩
  · rintro ⟨h,k⟩
    exact ⟨sc,(finiteDirect _).mp h,atEveryPoint inferInstance x
      ((finiteDirect _).mpr (transferFinite (symmetry X x) ((finiteDirect _).mp k)))⟩
open Standard.Singular.Theta in
theorem collapseOrder (cw : CWApprox) (wi : Singular.Hatcher)
    (iso : Isomorphism chain) (nn : Singular.homEulerLaw)
    (pos : Singular.homPresentation iso) (sv : FreeCubes.fixedVertices)
    (ss : SerreQuotient.source) (f : Fibration) (x : fibre f)
    (ke : kSpace f.total) (kb : kSpace f.base)
    (se : SimplyConnectedSpace f.total) (sb : SimplyConnectedSpace f.base)
    (sf : SimplyConnectedSpace (fibre f))
    (hc : Module.Finite ℚ (DirectSum ℕ (Singular.S (fibre f))))
    (hp : Module.Finite ℚ (DirectSum ℕ (RightPi (fibre f) x)))
    (ne : Singular.chi (fibre f) ≠ 0) :
    ∀ r a b (hr : 2 ≤ r), d (canonical f.p x.val) r a (a+b) hr = 0 :=
  collapsePaper cw wi iso nn pos sv ss f x ke kb se sb sf hc
    ((finiteDirect _).mpr (transferFinite (symmetry _ x) ((finiteDirect _).mp hp))) ne
end PrintedOrder
end
#check PrintedOrder.collapseOrder
#print axioms PrintedOrder.pureOrder
#print axioms PrintedOrder.ellipticOrder
#print axioms PrintedOrder.collapseOrder
