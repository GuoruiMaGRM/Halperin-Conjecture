import Standard.VertexSerre
noncomputable section
namespace Standard.Singular

def simplex (n : ℕ) := {t : Fin (n+1) → ℝ // (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}
instance (n : ℕ) : TopologicalSpace (simplex n) := by unfold simplex; infer_instance
def face {n : ℕ} (i : Fin (n+2)) : C(simplex n,simplex (n+1)) where
  toFun t := ⟨Fin.insertNth (α := fun _ => ℝ) i 0 t.val,by
    constructor
    · intro j
      cases j using Fin.succAboveCases i with
      | p j => simpa using t.property.1 j
      | x => simp
    · rw [Fin.sum_univ_succAbove _ i]
      simp [t.property.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    cases j using Fin.succAboveCases i with
    | p j =>
      simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply j : Continuous (fun x : Fin (n+1) → ℝ => x j)).comp continuous_subtype_val
    | x => simp only [Fin.insertNth_apply_same]; exact continuous_const

abbrev Co (X : TopCat.{0}) (n : ℕ) := C(simplex n,X) → ℚ
def d (X : TopCat.{0}) (n : ℕ) : Co X n →ₗ[ℚ] Co X (n+1) where
  toFun z u := ∑ i : Fin (n+2), (-1 : ℚ)^i.val * z (u.comp (face i))
  map_add' := by intros; ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro a z
    ext u
    simp only [Pi.smul_apply, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
def B (X : TopCat.{0}) : (n : ℕ) → Submodule ℚ (Co X n)
  | 0 => ⊥
  | n+1 => LinearMap.range (d X n)
abbrev Z (X : TopCat.{0}) (n : ℕ) := LinearMap.ker (d X n)
def R (X : TopCat.{0}) (n : ℕ) := (B X n).comap (Z X n).subtype
abbrev S (X : TopCat.{0}) (n : ℕ) := Z X n ⧸ R X n
variable {X Y : TopCat.{0}} (f : C(X,Y))
def pullZ (n : ℕ) : Z Y n →ₗ[ℚ] Z X n where
  toFun z := ⟨fun u => z.val (f.comp u), LinearMap.mem_ker.mpr
    (funext fun u => congrFun (LinearMap.mem_ker.mp z.property) (f.comp u))⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
def mapS (n : ℕ) : S Y n →ₗ[ℚ] S X n :=
  (R Y n).mapQ _ (pullZ f n) (by
    intro z hz
    change z.val ∈ B Y n at hz
    change (pullZ f n z).val ∈ B X n
    cases n with
    | zero =>
      have e : z.val = 0 := hz
      exact (show (pullZ f 0 z).val = 0 from funext fun u => congrFun e (f.comp u))
    | succ n =>
      obtain ⟨w,hw⟩ := hz
      exact ⟨fun u => w (f.comp u),funext fun u => congrFun hw (f.comp u)⟩)

def Hatcher : Prop := ∀ (X Y : TopCat.{0}) (c : C(Y,X)), weak c →
    ∀ n, Function.Bijective (mapS c n)

structure Comparison where
  e : ∀ (X : TopCat.{0}) (n : ℕ), H X n ≃ₗ[ℚ] S X n
  naturality : ∀ (X Y : TopCat.{0}) (c : C(Y,X)) n a,
    e Y n (induced c n a) = mapS c n (e X n a)

theorem weakTransfer (ha : Hatcher) (t : Comparison) : WeakCohomology := by
  intro X Y c _ _ _ wc n
  have eq : ⇑(induced c n) = (t.e Y n).symm ∘ (mapS c n) ∘ (t.e X n) := by
    ext a
    simp only [Function.comp_apply,← t.naturality,LinearEquiv.symm_apply_apply]
  rw [eq]
  exact (t.e Y n).symm.bijective.comp ((ha X Y c wc n).comp (t.e X n).bijective)
end Standard.Singular
