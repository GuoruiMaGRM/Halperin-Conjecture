import Standard.LocalTrivial
import Standard.CohRing
import Mathlib.RingTheory.TensorProduct.Basic
noncomputable section
namespace Standard
namespace Based
open Ordinary Filtration
open scoped TensorProduct
variable {X Y : TopCat.{0}} {x : X} {y : Y} {n m : ℕ}

structure Point (X : TopCat.{0}) where
  x : X
  conn : PathConnectedSpace X

variable (h : Associative) (s : Homology) (p : Point X) (q : Point Y)
abbrev Gr (p : Point X) := DirectSum ℕ (HV p.x)
abbrev inG (p : Point X) := DirectSum.lof ℚ ℕ (HV p.x)

def sumIso (s : Homology) (p : Point X) : SumH X ≃ₗ[ℚ] Gr p :=
  LinearEquiv.ofBijective (DirectSum.lmap (restrict p.x))
    ⟨(DirectSum.lmap_injective _).mpr (fun i => (bijective p.x s p.conn i).1),
     (DirectSum.lmap_surjective _).mpr (fun i => (bijective p.x s p.conn i).2)⟩

def onTotal (h : Associative) (s : Homology) (p : Point X) :
    (total h X).A ≃ₗ[ℚ] Gr p := sumIso s p

theorem onPut (i : ℕ) (a : H X i) : onTotal h s p ((total h X).inc i a) =
    inG p i (restrict p.x i a) := by
  change sumIso s p (put X i a) = _
  exact DirectSum.lmap_lof (restrict p.x) i a

def lift (s : Homology) (p : Point X) (z : ZV p.x n) : cycles X n :=
  (liftCycle p.x s p.conn z).choose

def elem (p : Point X) (z : ZV p.x n) := inG p n ((RV p.x n).mkQ z)

theorem sameClass (u v : ZV x n)
    (e : ∀ c, based x c → u.val c = v.val c) :
    (RV x n).mkQ u = (RV x n).mkQ v := by
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact (le_sup_right : vanishAt x n ≤ boundaries X n ⊔ vanishAt x n)
    (show u.val - v.val ∈ vanishAt x n from fun t ht => sub_eq_zero.mpr (e t ht))

theorem onLift (z : ZV p.x n) :
    (onTotal h s p).symm (elem p z) = (total h X).inc n (cls (lift s p z)) := by
  apply (onTotal h s p).injective
  rw [LinearEquiv.apply_symm_apply,onPut]
  exact congrArg (inG p n) (sameClass z (incl p.x n (lift s p z))
    (fun u hu => ((liftCycle p.x s p.conn z).choose_spec u hu).symm))

def pairV (s : Homology) (p : Point X) (a : ZV p.x m) (b : ZV p.x n) :
    ZV p.x (m+n) := by
  refine ⟨cup a.val b.val, cupNormalized a.property.1 b.property.1,?_⟩
  intro u hu
  have e := cup_agree (liftCycle p.x s p.conn a).choose_spec
    (liftCycle p.x s p.conn b).choose_spec
  exact (delta_agree e u hu).symm.trans
    (congrFun (LinearMap.mem_ker.mp (pair (lift s p a) (lift s p b)).property.2) u)

theorem mulLift (a : ZV p.x m) (b : ZV p.x n) :
    (onTotal h s p).symm (elem p (pairV s p a b)) =
      (onTotal h s p).symm (elem p a) * (onTotal h s p).symm (elem p b) := by
  rw [onLift h s p a,onLift h s p b]
  obtain ⟨w,hw,mul⟩ := (total h X).product m n (lift s p a) (lift s p b)
  rw [← mul]
  apply (onTotal h s p).injective
  rw [LinearEquiv.apply_symm_apply,onPut]
  apply congrArg (inG p (m+n))
  apply sameClass (pairV s p a b) (incl p.x (m+n) w)
  intro u hu
  change cup a.val b.val u = w.val u
  rw [hw]
  exact (cup_agree (liftCycle p.x s p.conn a).choose_spec
    (liftCycle p.x s p.conn b).choose_spec u hu).symm

def tens (h : Associative) (s : Homology) (p : Point X) (q : Point Y) :=
  TensorProduct.congr (onTotal h s p) (onTotal h s q)

def plain (h : Associative) (s : Homology) (p : Point X) (q : Point Y)
    (a b : Gr p ⊗[ℚ] Gr q) :=
  tens h s p q ((tens h s p q).symm a * (tens h s p q).symm b)

/-- The transported product is the ordinary tensor product of the two
actual vertex cup products. The Koszul sign is applied separately. -/
theorem plain_pure {i j : ℕ} (a : ZV p.x i) (b : ZV q.x j) (c : ZV p.x m) (d : ZV q.x n) :
    plain h s p q (elem p a ⊗ₜ[ℚ] elem q b) (elem p c ⊗ₜ[ℚ] elem q d) =
      elem p (pairV s p a c) ⊗ₜ[ℚ] elem q (pairV s q b d) := by
  apply (tens h s p q).symm.injective
  unfold plain
  rw [LinearEquiv.symm_apply_apply]
  simp only [tens,TensorProduct.congr_symm,TensorProduct.congr_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,mulLift]
end Based
end Standard
