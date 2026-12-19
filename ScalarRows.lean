import ConstantCup
namespace R6.ScalarRows
open ConstantCohomology ConstantCup
noncomputable section
variable {k B : Type} [Field k] [Ring B] [Algebra k B]

structure Rows (k : Type) [Field k] where
  X : ℤ → Type
  a : ∀ p, (X (p-1) → k) →ₗ[k] (X p → k)
  b : ∀ p, (X p → k) →ₗ[k] (X (p+1) → k)
  faces : ∀ p q, X (p+q) → Option (X p × X q)
  closed : ∀ p q x y, b p x = 0 → b q y = 0 → b (p+q) (cup (faces p q) x y) = 0
  one : b 0 (fun _ => 1) = 0

variable (R : Rows k)
abbrev HH (p : ℤ) := H (R.a p) (R.b p)
abbrev Z (p : ℤ) := LinearMap.ker (R.b p)
abbrev cls (p : ℤ) := (boundaries (R.a p) (R.b p)).mkQ

def times (p q : ℤ) (x : Z R p) (y : Z R q) : Z R (p+q) :=
  ⟨cup (R.faces p q) x.val y.val, LinearMap.mem_ker.mpr (R.closed p q _ _
    (LinearMap.mem_ker.mp x.property) (LinearMap.mem_ker.mp y.property))⟩

def oneZ : Z R 0 := ⟨fun _ => 1,LinearMap.mem_ker.mpr R.one⟩
def oneH := cls R 0 (oneZ R)

structure Base (B : Type) [Ring B] [Algebra k B] where
  sum : DirectSum ℤ (HH R) ≃ₗ[k] B
  one : sum (DirectSum.lof k ℤ (HH R) 0 (oneH R)) = 1
  mul : ∀ p q x y,
    sum (DirectSum.lof k ℤ (HH R) p (cls R p x)) * sum (DirectSum.lof k ℤ (HH R) q (cls R q y)) =
    sum (DirectSum.lof k ℤ (HH R) (p+q) (cls R (p+q) (times R p q x y)))

def baseClass (T : Base R B) (p : ℤ) (x : Z R p) :=
  T.sum (DirectSum.lof k ℤ (HH R) p (cls R p x))

theorem generate (T : Base R B) {motive : B → Prop} (x : B)
    (zero : motive 0) (pure : ∀ p u, motive (baseClass R T p u))
    (add : ∀ a b, motive a → motive b → motive (a+b)) : motive x := by
  obtain ⟨z,rfl⟩ := T.sum.surjective x
  induction z using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | of p u =>
    obtain ⟨x,rfl⟩ := (boundaries (R.a p) (R.b p)).mkQ_surjective u
    exact pure _ _
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- Every pair of vertices is joined by a singular one-simplex. -/
structure Connected where
  pt : R.X 0
  path : R.X 0 → R.X 0 → R.X (0+1)
  ends : ∀ x u v, R.b 0 x (path u v) = x v - x u
  prev : ∀ y, R.a 0 y = 0

variable (J : Connected R)
include J in
theorem constants : Function.Bijective (fun c : k => c • oneH R) := by
  constructor
  · intro c d h
    change c • cls R 0 (oneZ R) = d • cls R 0 (oneZ R) at h
    rw [← map_smul,← map_smul,← sub_eq_zero,← map_sub] at h
    have t := (Submodule.Quotient.mk_eq_zero _).mp h
    obtain ⟨y,hy⟩ := LinearMap.mem_range.mp t
    rw [J.prev] at hy
    have e := congrFun hy J.pt
    change 0 = c * 1 - d * 1 at e
    rw [mul_one,mul_one] at e
    exact sub_eq_zero.mp e.symm
  · intro u
    obtain ⟨v,rfl⟩ := (boundaries (R.a 0) (R.b 0)).mkQ_surjective u
    refine ⟨v.val J.pt,?_⟩
    unfold oneH
    dsimp only
    rw [← map_smul]
    apply congrArg (cls R 0)
    apply Subtype.ext
    funext w
    change v.val J.pt * 1 = v.val w
    have h := J.ends v.val J.pt w
    rw [LinearMap.mem_ker.mp v.property] at h
    rw [mul_one]
    exact (sub_eq_zero.mp h.symm).symm

def degreeZero : k ≃ₗ[k] HH R 0 :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (HH R 0) (oneH R)) (constants R J)
end
end R6.ScalarRows
