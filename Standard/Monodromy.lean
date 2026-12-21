import Standard.CoeffRel
noncomputable section
namespace Standard.Coeff
open Filtration
open scoped Classical
variable {B : TopCat.{0}} (b : B) (M : Type) [AddCommGroup M] [Module ℚ M]
/-- A coefficient system in the one-vertex convention of Serre II §3. -/
abbrev System := FundamentalGroup B b →* (M ≃ₗ[ℚ] M)
variable {b M}
theorem trivial (h : SimplyConnectedSpace B) (T : System b M)
    (g : FundamentalGroup B b) : T g = LinearEquiv.refl ℚ M := by
  letI : Subsingleton (Path.Homotopic.Quotient b b) := (simply_connected_iff_paths_homotopic.mp h).2 b b
  have e : g = 1 := CategoryTheory.Iso.ext (Subsingleton.elim (α:=Path.Homotopic.Quotient b b) _ _)
  rw [e,map_one]
  rfl
theorem unique (h : SimplyConnectedSpace B) (T U : System b M) : T = U :=
  MonoidHom.ext fun g => (trivial h T g).trans (trivial h U g).symm

def edge {n : ℕ} (u : Cube B n) (hu : based b u) (j : Fin n) : Path b b where
  toFun t := u (Function.update (fun _ => 0) j t)
  continuous_toFun := u.continuous.comp (continuous_const.update j continuous_id)
  source' := hu _ (fun i => by simp [Function.update_apply])
  target' := hu _ (fun i => by by_cases hi : i = j <;> simp [Function.update_apply,hi])

variable (T : System b M) (i : ℕ)
attribute [local instance] Path.Homotopic.setoid
def twist (a : Cube B i → M) (u : Cube B (i+1)) (hu : based b u) :=
  ∑ j : Fin (i+1), (-1:ℚ)^j.val •
    ((T (FundamentalGroup.fromPath ⟦edge u hu j⟧)).symm
      (a (u.comp (face j 1))) - a (u.comp (face j 0)))
theorem untwist (h : SimplyConnectedSpace B) (a : Cube B i → M) (u) (hu : based b u) :
    twist T i a u hu = differential M i a u := by
  simp only [twist,trivial h,LinearEquiv.refl_symm,LinearEquiv.refl_apply,differential]

def localCycles : Submodule ℚ (Cube B i → M) where
  carrier := {a | (∀ u, degenerate u → a u = 0) ∧ ∀ u (hu : based b u), twist T i a u hu = 0}
  zero_mem' := ⟨fun u _ => rfl, fun u hu => by simp [twist]⟩
  add_mem' := by
    rintro a d ⟨ha,ca⟩ ⟨hd,cd⟩
    refine ⟨fun u hu => by simp [ha u hu,hd u hu],fun u hu => ?_⟩
    refine Eq.trans ?_ (show twist T i a u hu + twist T i d u hu = 0 by rw [ca,cd,add_zero])
    simp only [twist,Pi.add_apply,map_add,← Finset.sum_add_distrib,← smul_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_sub_add_comm]
  smul_mem' := by
    rintro r a ⟨ha,ca⟩
    refine ⟨fun u hu => by simp [ha u hu],fun u hu => ?_⟩
    have e := congrArg (fun v : M => r • v) (ca u hu)
    simp only [twist,Pi.smul_apply,map_smul,← smul_sub]
    simpa only [twist,Finset.smul_sum,smul_zero,smul_comm r] using e

def localExact : (n : ℕ) → (Cube B n → M) → Prop
  | 0,a => ∀ u, based b u → a u = 0
  | n+1,a => ∃ g : Cube B n → M, (∀ u, degenerate u → g u = 0) ∧
    ∀ u (hu : based b u), twist T n g u hu = a u
theorem exactIff (h : SimplyConnectedSpace B) (a : Cube B i → M) :
    localExact T i a ↔ exactV b M i a := by
  cases i with
  | zero => rfl
  | succ n => simp only [localExact,exactV,untwist T _ h]
variable [Module.Finite ℚ M]
theorem reduce (h : SimplyConnectedSpace B) :
    cycles b M i = localCycles T i := by
  ext a
  rw [cyclesIff]
  change _ ↔ (_ ∧ ∀ u (hu : based b u), twist T i a u hu = 0)
  simp only [untwist T _ h]
end Standard.Coeff
