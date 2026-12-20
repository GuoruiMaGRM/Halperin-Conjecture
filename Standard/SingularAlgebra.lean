import Standard.ThetaCup
noncomputable section
namespace Standard.Singular
open Ordinary Theta
variable (h : Associative) (iso : Isomorphism chain) (X : TopCat.{0})

abbrev cmp := comparison chain iso
def allEquiv : (total h X).A ≃ₗ[ℚ] AllS X := whole (cmp iso) X
def times (u v : AllS X) : AllS X :=
  let e := allEquiv h iso X
  e (e.symm u * e.symm v)

def singRing : Ring (AllS X) := by
  let e := allEquiv h iso X
  letI : Mul (AllS X) := ⟨times h iso X⟩
  letI : One (AllS X) := ⟨e 1⟩
  letI : NatCast (AllS X) := ⟨fun n => e n⟩
  letI : IntCast (AllS X) := ⟨fun n => e n⟩
  letI : Pow (AllS X) ℕ := ⟨fun a n => e (e.symm a ^ n)⟩
  exact Function.Injective.ring e.symm e.symm.injective (map_zero _)
    (e.symm_apply_apply _) (map_add _) (fun _ _ => e.symm_apply_apply _)
    (map_neg _) (map_sub _) (fun n a => map_nsmul e.symm n a) (fun n a => map_zsmul e.symm n a)
    (fun _ _ => e.symm_apply_apply _) (fun _ => e.symm_apply_apply _) (fun _ => e.symm_apply_apply _)

def singAlg : letI := singRing h iso X; Algebra ℚ (AllS X) := by
  letI := singRing h iso X
  apply Algebra.ofModule
  · intro r x y
    change times h iso X (r • x) y = r • times h iso X x y
    simp only [times,map_smul,smul_mul_assoc]
  · intro r x y
    change times h iso X x (r • y) = r • times h iso X x y
    simp only [times,map_smul,mul_smul_comm]
end Standard.Singular
