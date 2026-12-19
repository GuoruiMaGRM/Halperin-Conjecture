import Bridge
import Mathlib.LinearAlgebra.Basis.VectorSpace
noncomputable section
namespace R6.Splitting
open MvPolynomial Start
variable {k σ : Type} [Field k]

theorem fieldSplit (F : k →+* k) : Nonempty (Split k F) := by
  letI : Module k (ULift.{0} k) := Module.compHom (ULift.{0} k) F
  let u : k →ₗ[k] ULift.{0} k :=
    { toFun := fun x => ⟨F x⟩
      map_add' := by intro x y; apply ULift.ext; exact map_add F x y
      map_smul' := by intro x y; apply ULift.ext; exact map_mul F x y }
  have hi : Function.Injective u := by
    intro x y e
    exact F.injective (congrArg ULift.down e)
  obtain ⟨v,hv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨⟨fun x => v ⟨x⟩,?_,map_zero v,fun x y => map_add v ⟨x⟩ ⟨y⟩,?_⟩⟩
  · intro x
    exact DFunLike.congr_fun hv x
  · intro x y
    rw [mul_comm x,mul_comm _ y]
    exact v.map_smul' y (ULift.up x)

variable {q : ℕ}
theorem scaleLe (hq : 0 < q) (a b : σ →₀ ℕ) : q • a ≤ q • b ↔ a ≤ b := by
  constructor
  · intro h i
    have e := h i
    simp only [Finsupp.smul_apply,smul_eq_mul] at e
    exact Nat.le_of_mul_le_mul_left e hq
  · intro h i
    simp only [Finsupp.smul_apply,smul_eq_mul]
    exact Nat.mul_le_mul_left q (h i)

theorem scaleInj (hq : 0 < q) : Function.Injective (fun a : σ →₀ ℕ => q • a) :=
  fun a b h => le_antisymm ((scaleLe hq a b).mp (le_of_eq h)) ((scaleLe hq b a).mp (ge_of_eq h))

variable {F : k →+* k}
local notation "S" => MvPolynomial σ k
def extract (hq : 0 < q) (s : Split k F) (x : S) : S :=
  Finsupp.mapRange s.P s.zero
    (Finsupp.comapDomain (fun a : σ →₀ ℕ => q • a) (x : (σ →₀ ℕ) →₀ k)
      (scaleInj hq).injOn)

theorem coefficient (hq : 0 < q) (s : Split k F) (x : S) (a : σ →₀ ℕ) :
    coeff a (extract hq s x) = s.P (coeff (q • a) x) := rfl

theorem additive (hq : 0 < q) (s : Split k F) (x y : S) :
    extract hq s (x+y) = extract hq s x + extract hq s y := by
  ext a
  rw [coefficient,coeff_add,coeff_add,coefficient,coefficient,s.add]

theorem mono (hq : 0 < q) (s : Split k F) (x : S) (a : σ →₀ ℕ) (c : k) :
    extract hq s (x * monomial (q • a) (F c)) = extract hq s x * monomial a c := by
  classical
  ext b
  rw [coefficient,coeff_mul_monomial',coeff_mul_monomial']
  by_cases h : a ≤ b
  · have eq : q • b - q • a = q • (b-a) := by
      ext i
      simp only [Finsupp.tsub_apply,Finsupp.smul_apply,smul_eq_mul,Nat.mul_sub]
    rw [if_pos ((scaleLe hq a b).mpr h),if_pos h,eq,s.mul,coefficient]
  · rw [if_neg (mt (scaleLe hq a b).mp h),if_neg h,s.zero]

theorem polynomialSplit (hq : 0 < q) (s : Split k F) (hk : ∀ c, F c = c^q)
    (G : S →+* S) (hp : ∀ x, G x = x^q) : Nonempty (Split S G) := by
  have mult : ∀ x y : S, extract hq s (x * G y) = extract hq s x * y := by
    intro x y
    induction y using MvPolynomial.induction_on' with
    | add a b ha hb => rw [map_add,mul_add,additive,ha,hb,mul_add]
    | monomial a c => rw [hp,monomial_pow,← hk,mono]
  have unit : extract hq s (1 : S) = 1 := by
    classical
    rw [← C_1,C_apply]
    ext a
    rw [coefficient,coeff_monomial,coeff_monomial]
    have iff : (0 : σ →₀ ℕ) = q • a ↔ 0 = a := by
      constructor
      · intro e; apply scaleInj hq; simpa using e
      · intro e; rw [← e,smul_zero]
    simp only [iff]
    split
    · simpa only [map_one] using s.left 1
    · exact s.zero
  refine ⟨⟨extract hq s,?_,?_,additive hq s,mult⟩⟩
  · intro x
    simpa only [one_mul,unit] using mult 1 x
  · ext a
    rw [coefficient,coeff_zero,coeff_zero,s.zero]

theorem frobeniusSplit (p u : ℕ) [Fact p.Prime] [CharP k p] [CharP S p] :
    Nonempty (Split S (iterateFrobenius S p u)) := by
  obtain ⟨s⟩ := fieldSplit (iterateFrobenius k p u)
  exact polynomialSplit (pow_pos (Fact.out : p.Prime).pos u) s (fun _ => rfl) _ (fun _ => rfl)
end R6.Splitting
