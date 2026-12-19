import Standard.Coordinates
import Standard.Structure
import Meier
noncomputable section
namespace Standard
namespace Filtration
open R6 R6.TensorSlice R6.MeierDifferential R6.SerrePage TensorProduct
variable {X Y W : TopCat.{0}} {p : C(X,Y)} {x : X} {r : ℕ}
    {A : Type} [CommRing A] [Algebra ℚ A] {G : ℤ → Submodule ℚ A}
    {B : Total W}

structure Rows (B : Total W) (G : ℤ → Submodule ℚ A) (C : Frame p x r (B.A ⊗[ℚ] A)) : Prop where
  vertical : ∀ (i n : ℕ) a, C.put i n a ∈ layer B.A (G ((n:ℤ)-i))
  pure : ∀ (i n : ℕ) (b : H W i) (a : A), a ∈ G n →
    ∃ v, C.put i (i+n) v = B.inc i b ⊗ₜ[ℚ] a

namespace Rows
variable {C : Frame p x r (B.A ⊗[ℚ] A)} (R : Rows B G C)
include R
theorem advance (h : ZeroAt p x r) : Rows B G (C.advance h) where
  vertical := fun i n a => R.vertical i n (previous h i n a)
  pure := by
    intro i n b a ha
    obtain ⟨v,hv⟩ := R.pure i n b a ha
    exact ⟨(previous h i (i+n)).symm v,by simp [Frame.advance,hv]⟩

theorem unitTensor (n : ℕ) (a : A) (ha : a ∈ G n) :
    ∃ v, C.put 0 n v = (1:B.A) ⊗ₜ[ℚ] a := by
  have h := R.pure 0 n (cls (constant W 1)) a ha
  rw [B.unit] at h
  exact Eq.mp (congrArg (fun k => ∃ v, C.put 0 k v = (1:B.A) ⊗ₜ[ℚ] a) (Nat.zero_add n)) h

theorem parity (n : ℕ) (hn : Even n) (a : A) (ha : a ∈ G n) :
    C.sign ((1:B.A) ⊗ₜ[ℚ] a) = (1:B.A) ⊗ₜ[ℚ] a := by
  obtain ⟨v,hv⟩ := R.unitTensor n a ha
  rw [← hv,C.signPut,hn.neg_one_pow,one_smul]

theorem move (k : ℕ) (hr : r = k+2) (h : 2 ≤ r) (neg : ∀ b, b < 0 → G b = ⊥)
    (b : ℤ) (z : B.A ⊗[ℚ] A) (hz : z ∈ layer B.A (G b)) :
    C.op h z ∈ layer B.A (G (b-(k+1:ℤ))) := by
  suffices layer B.A (G b) ≤ (layer B.A (G (b-(k+1:ℤ)))).comap (C.op h) from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨u,a,ha,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap]
  by_cases hb : b < 0
  · rw [neg b hb] at ha
    rw [show a = 0 from ha,tmul_zero,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hb)
  obtain ⟨M,hu⟩ := B.expansion u
  rw [← hu,sum_tmul,map_sum]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨v,hv⟩ := R.pure i n (B.pr i u) a ha
  rw [← hv,C.opPut]
  have eq : (n:ℤ)-(k+1:ℤ) = (↑(i+n+1:ℕ):ℤ)-↑(i+r:ℕ) := by omega
  rw [eq]
  exact R.vertical _ _ _

def model (R : Rows B G C) (k : ℕ) (hr : r = k+2) (one : (1:A) ∈ G 0)
    (neg : ∀ b, b < 0 → G b = ⊥) : Page ℚ k where
  E := B.A ⊗[ℚ] A
  V b := layer B.A (G b)
  d := C.op (by omega)
  sign := C.sign
  sign_one := R.parity 0 Even.zero 1 one
  square := C.square _
  rule := C.rule _
  shift := R.move k hr _ neg

theorem vanish (k : ℕ) (hr : r = k+2) (one : (1:A) ∈ G 0)
    (neg : ∀ b, b < 0 → G b = ⊥) (rigid : Rigid G)
    (even : ∀ P : A → Prop, (∀ a b, P a → P b → P (a+b)) →
      (∀ n : ℕ, Even n → ∀ a ∈ G n, P a) → ∀ a, P a) : ZeroAt p x r := by
  let P := R.model k hr one neg
  let chart : Chart B.A G P :=
    { e := AlgEquiv.refl
      vertical := fun _ _ => Iff.rfl
      even := by
        change ∀ a, C.sign ((1:B.A) ⊗ₜ[ℚ] a) = (1:B.A) ⊗ₜ[ℚ] a
        apply even
        · intro a b ha hb
          rw [tmul_add,map_add,ha,hb]
        · exact R.parity }
  exact C.detect (by omega) (MeierDifferential.zero chart one neg rigid)

omit R in
theorem collapse {D : Frame p x 2 (B.A ⊗[ℚ] A)} (S : Rows B G D)
    (one : (1:A) ∈ G 0) (neg : ∀ b, b < 0 → G b = ⊥) (rigid : Rigid G)
    (even : ∀ P : A → Prop, (∀ a b, P a → P b → P (a+b)) →
      (∀ n : ℕ, Even n → ∀ a ∈ G n, P a) → ∀ a, P a) : Collapse p x := by
  have step (k : ℕ) : ∃ U : Frame p x (k+2) (B.A ⊗[ℚ] A), Rows B G U := by
    induction k with
    | zero => exact ⟨D,S⟩
    | succ k ih =>
      obtain ⟨U,hU⟩ := ih
      exact ⟨_,hU.advance (hU.vanish k rfl one neg rigid even)⟩
  intro t i n ht z
  obtain ⟨k,rfl⟩ : ∃ k, t = k+2 := ⟨t-2,by omega⟩
  obtain ⟨U,hU⟩ := step k
  exact hU.vanish k rfl one neg rigid even i n z
end Rows
end Filtration
end Standard
