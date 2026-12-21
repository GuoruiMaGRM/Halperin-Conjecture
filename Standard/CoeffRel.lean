import Standard.Coefficient
noncomputable section
namespace Standard.Coeff
open Based Filtration
variable {B : TopCat.{0}} (b : B) (M : Type) [AddCommGroup M] [Module ℚ M]
  [Module.Finite ℚ M]
def exactV : (i : ℕ) → (Cube B i → M) → Prop
  | 0,a => ∀ u, based b u → a u = 0
  | i+1,a => ∃ g : Cube B i → M, (∀ u, degenerate u → g u = 0) ∧
    ∀ u, based b u → differential M i g u = a u

theorem scalarExact (i : ℕ) (a : ZV b i) :
    a ∈ RV b i ↔ exactV b ℚ i a.val := by
  change a.val ∈ boundaries B i ⊔ vanishAt b i ↔ _
  cases i with
  | zero => rw [boundaries,bot_sup_eq];rfl
  | succ i =>
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,z,hz,e⟩
      refine ⟨g,hg,fun u hu => ?_⟩
      have eh := congrFun e u
      rw [Pi.add_apply,hz u hu,add_zero] at eh
      exact eh
    · rintro ⟨g,hg,e⟩
      refine ⟨_,⟨g,hg,rfl⟩,a.val - delta B i g,?_,add_sub_cancel _ _⟩
      intro u hu
      exact sub_eq_zero.mpr (e u hu).symm

theorem relation (i : ℕ) (a : cycles b M i) :
    a ∈ LinearMap.ker (classes b M i) ↔ exactV b M i a.val := by
  rw [LinearMap.mem_ker,funext_iff]
  have eq (k : Idx M) : classes b M i a k = 0 ↔ exactV b ℚ i (component M i a.val k) :=
    (Submodule.Quotient.mk_eq_zero _).trans (scalarExact b i (part b M i k a))
  change (∀ k, classes b M i a k = 0) ↔ _
  simp_rw [eq]
  cases i with
  | zero =>
    constructor
    · intro h u hu
      apply (coords M).injective
      rw [map_zero]
      exact funext fun k => h k u hu
    · intro h k u hu
      simp [component,h u hu]
  | succ i =>
    constructor
    · intro h
      simp only [exactV] at h
      choose g hg e using h
      refine ⟨combine M i g,?_,?_⟩
      · intro u hu
        apply (coords M).injective
        simp [combine,funext fun k => hg k u hu]
        rfl
      · intro u hu
        apply (coords M).injective
        funext k
        change component M (i+1) (differential M i (combine M i g)) k u = _
        rw [coordinateD,extract]
        exact e k u hu
    · rintro ⟨g,hg,e⟩ k
      refine ⟨component M i g k,fun u hu => by simp [component,hg u hu],?_⟩
      intro u hu
      change delta B i (component M i g k) u = _
      rw [← coordinateD]
      simp only [component,e u hu]
end Standard.Coeff
