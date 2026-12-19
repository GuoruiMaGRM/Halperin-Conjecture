import ReducedRow
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.RingTheory.Kaehler.Basic
namespace R6.LocalDifferential
open TrivSqZeroExt
noncomputable section
variable {k S E V : Type} [Field k] [CommRing S] [Algebra k S] [CommRing E]
  [Algebra k E] [AddCommGroup V] [Module E V] [Module k V] [IsScalarTower k E V]

-- A derivation on a presentation, with values in an E-module, extends
-- through the quotient and the localization. Use a square-zero extension.
theorem extend (J : Ideal S) [Algebra (S ⧸ J) E]
    (W : Submonoid (S ⧸ J)) [IsLocalization W E] (π : S →+* E)
    (factor : ∀ x, π x = algebraMap (S ⧸ J) E (Ideal.Quotient.mk J x))
    (base : ∀ c : k, π (algebraMap k S c) = algebraMap k E c)
    (δ : S → V) (add : ∀ x y, δ (x+y) = δ x + δ y)
    (const : ∀ c : k, δ (algebraMap k S c) = 0)
    (prod : ∀ x y, δ (x*y) = π x • δ y + π y • δ x)
    (kill : ∀ x ∈ J, δ x = 0) :
    ∃ D : Derivation k E V, ∀ x, D (π x) = δ x := by
  let un : Eᵐᵒᵖ →+* E :=
    { toFun := MulOpposite.unop
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun x y => mul_comm y.unop x.unop }
  letI : Module Eᵐᵒᵖ V := Module.compHom V un
  letI : IsCentralScalar E V := ⟨fun _ _ => rfl⟩
  let F : S →+* TrivSqZeroExt E V :=
    { toFun := fun x => (π x, δ x)
      map_one' := TrivSqZeroExt.ext (map_one π) (by simpa using const 1)
      map_zero' := TrivSqZeroExt.ext (map_zero π) (by simpa using const 0)
      map_add' := fun x y => TrivSqZeroExt.ext (map_add π x y) (add x y)
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul π x y) (prod x y) }
  have zero : ∀ x ∈ J, F x = 0 := by
    intro x hx
    apply TrivSqZeroExt.ext
    · change π x = 0
      rw [factor,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
    · exact kill x hx
  let g := Ideal.Quotient.lift J F zero
  have fstg : ∀ x, (g x).fst = algebraMap (S ⧸ J) E x := by
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact factor x
  have units : ∀ w : W, IsUnit (g w) := by
    intro w
    rw [isUnit_iff_isUnit_fst,fstg]
    exact IsLocalization.map_units E w
  let L : E →+* TrivSqZeroExt E V := IsLocalization.lift units
  have lift : ∀ x, L (π x) = F x := by
    intro x
    rw [factor]
    exact IsLocalization.lift_eq units _
  have fl : ∀ x, (L x).fst = x := by
    intro x
    obtain ⟨⟨a,w⟩,e⟩ := IsLocalization.surj W x
    change x * algebraMap _ E w.val = algebraMap _ E a at e
    apply (IsLocalization.map_units E w).mul_right_cancel
    rw [e, ← fstg a, ← fstg w.val]
    have z (y : S ⧸ J) : L (algebraMap _ E y) = g y := IsLocalization.lift_eq units y
    rw [← z,← z,← fst_mul,← map_mul,e]
  have leib (x y : E) : (L (x*y)).snd = x • (L y).snd + y • (L x).snd := by
    rw [map_mul,snd_mul,fl,fl,op_smul_eq_smul]
  let d : E →ₗ[k] V :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; rw [map_add,snd_add]
      map_smul' := by
        intro c x
        change (L (c • x)).snd = c • (L x).snd
        rw [Algebra.smul_def,leib,← base,lift]
        change π _ • _ + x • δ (algebraMap k S c) = _
        rw [const, smul_zero,add_zero,base,algebraMap_smul] }
  refine ⟨Derivation.mk' d leib,?_⟩
  intro x
  change (L (π x)).snd = δ x
  rw [lift]
  rfl
end
end R6.LocalDifferential
