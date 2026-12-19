import Standard.Simplex
noncomputable section
namespace Standard.Singular
open Ordinary MvPolynomial
def embed {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) : C(simplex m,simplex n) where
  toFun t := ⟨fun j => ∑ i, if f i = j then t.val i else 0,by
    constructor
    · intro j
      exact Finset.sum_nonneg (fun i _ => by split_ifs; exact t.property.1 i; exact le_rfl)
    · rw [Finset.sum_comm]
      simpa using t.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    apply continuous_finset_sum
    intro i _
    by_cases eq : f i = j
    · simp only [eq,if_true]
      exact (continuous_apply i : Continuous (fun x : Fin (m+1) → ℝ => x i)).comp continuous_subtype_val
    · simp only [eq,if_false]; exact continuous_const
variable {X : TopCat.{0}} {m n : ℕ}
def aw (a : Co X m) (b : Co X n) : Co X (m+n) := fun u =>
  a (u.comp (embed (fun i => ⟨i.val,by omega⟩))) *
  b (u.comp (embed (fun i => ⟨m+i.val,by omega⟩)))

abbrev AllS (X : TopCat.{0}) := DirectSum ℕ (S X)
abbrev incS (X : TopCat.{0}) := DirectSum.lof ℚ ℕ (S X)
def putZ (a : Z X m) := incS X m ((R X m).mkQ a)

def whole (t : Comparison) (X : TopCat.{0}) : SumH X ≃ₗ[ℚ] AllS X :=
  LinearEquiv.ofBijective (DirectSum.lmap (fun i => (t.e X i).toLinearMap))
    ⟨(DirectSum.lmap_injective _).mpr (fun i => (t.e X i).injective),
     (DirectSum.lmap_surjective _).mpr (fun i => (t.e X i).surjective)⟩
theorem wholePut (t : Comparison) (a : H X m) :
    whole t X (put X m a) = incS X m (t.e X m a) := by
  simp only [whole,put,incS,LinearEquiv.ofBijective_apply,DirectSum.lmap_lof]
  rfl

structure CartanSerre extends Comparison where
  cup_map : ∀ (X : TopCat.{0}) (m n : ℕ) (a : cycles X m) (b : cycles X n),
    ∃ (u : Z X m) (v : Z X n) (w : Z X (m+n)),
      putZ u = whole toComparison X (atom a) ∧ putZ v = whole toComparison X (atom b) ∧
      w.val = aw u.val v.val ∧ putZ w = whole toComparison X (atom (pair a b))

def finiteEll (X : TopCat.{0}) := SimplyConnectedSpace X ∧ finiteFamily (S X) ∧
    ∀ x : X, finiteFamily (ratPi X x)
def chi (X : TopCat.{0}) : ℤ := ∑ᶠ n : ℕ, (-1 : ℤ)^n * (Module.finrank ℚ (S X n) : ℤ)
def EulerLaw : Prop := ∀ X : TopCat.{0}, cellular X → finiteEll X → 0 ≤ chi X
def StructureLaw : Prop :=
  ∀ X : TopCat.{0}, cellular X → finiteEll X → 0 < chi X →
    ∃ (k : ℕ) (w d : Fin k → ℕ) (f : Fin k → MvPolynomial (Fin k) ℚ),
      (∀ i, 0 < w i) ∧ (∀ i, Even (w i)) ∧ (∀ i, 0 < d i) ∧
      (∀ i, IsWeightedHomogeneous w (f i) (d i)) ∧
      ∃ e : AllS X ≃ₗ[ℚ] (MvPolynomial (Fin k) ℚ ⧸ Ideal.span (Set.range f)),
        (∀ (m n : ℕ) (u : Z X m) (v : Z X n) (z : Z X (m+n)), z.val = aw u.val v.val →
          e (putZ z) = e (putZ u) * e (putZ v)) ∧
        ∀ (n : ℕ) (u : MvPolynomial (Fin k) ℚ), IsWeightedHomogeneous w u n →
          ∃ z, e (incS X n z) = Ideal.Quotient.mk (Ideal.span (Set.range f)) u
end Standard.Singular
