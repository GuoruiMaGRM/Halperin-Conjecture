import Standard.Filtration
import Mathlib.Tactic.NormNum

/-! Tests against the final-coordinate definition in Serre (1951), Ch. II,
§1, pp. 439–440. No use of the seven topological inputs. -/
open Standard Standard.Filtration
noncomputable section
namespace SerreConvention
variable {X : TopCat.{0}} {n : ℕ}

theorem noZeroCube (u : Cube X 0) : ¬ degenerate u := by
  rintro ⟨i,_⟩
  exact Fin.elim0 i

/-- The literal condition on the first n variables of an (n+1)-cube. -/
theorem lastCoordinate (u : Cube X (n+1)) :
    degenerate u ↔ ∀ t s : Box (n+1),
      (∀ i : Fin n, t i.castSucc = s i.castSucc) → u t = u s := by
  constructor
  · rintro ⟨j,hj,d⟩ t s agree
    have eq : j = Fin.last n := le_antisymm (Fin.le_last _) (hj _)
    subst j
    apply d
    intro i hi
    simpa only [Fin.castSucc_castPred] using agree (i.castPred hi)
  · intro d
    exact ⟨Fin.last n,Fin.le_last,fun t s h =>
      d t s (fun i => h _ (Fin.castSucc_ne_last i))⟩

theorem ordinary (z : Raw X (n+1)) : z ∈ normalized X (n+1) ↔
    ∀ u : Cube X (n+1), (∀ t s : Box (n+1),
      (∀ i : Fin n, t i.castSucc = s i.castSucc) → u t = u s) → z u = 0 :=
  ⟨fun h u d => h u ((lastCoordinate u).mpr d),
   fun h u d => h u ((lastCoordinate u).mp d)⟩

theorem filtered {B : TopCat.{0}} (p : C(X,B)) (x : X) (i : ℤ)
    (z : Raw X (n+1)) : z ∈ F p x i (n+1) ↔
    ∀ u : Cube X (n+1), based x u →
      ((∀ t s : Box (n+1), (∀ j : Fin n, t j.castSucc = s j.castSucc) → u t = u s) ∨
        ∃ k : ℕ, (k : ℤ) < i ∧ first p u k) → z u = 0 := by
  simp only [← lastCoordinate]
  rfl

def wave : Cube (TopCat.of ℝ) 2 where
  toFun t := (t 1 : ℝ) * (1 - (t 1 : ℝ))
  continuous_toFun := by
    change Continuous (fun t : Box 2 => (t 1 : ℝ) * (1 - (t 1 : ℝ)))
    exact (continuous_subtype_val.comp (continuous_apply 1)).mul
      (continuous_const.sub (continuous_subtype_val.comp (continuous_apply 1)))

theorem vertices : based (X := TopCat.of ℝ) (0 : ℝ) wave := by
  intro t ht
  change (t 1 : ℝ) * (1 - (t 1 : ℝ)) = (0 : ℝ)
  rcases ht 1 with h|h <;> simp [h]

theorem ignoresFirst (t s : Box 2) (h : t 1 = s 1) : wave t = wave s := by
  change (t 1 : ℝ) * (1 - (t 1 : ℝ)) = (s 1 : ℝ) * (1 - (s 1 : ℝ))
  rw [h]

theorem variesLast : ¬ (∀ t s : Box 2, t 0 = s 0 → wave t = wave s) := by
  intro h
  let m : unitInterval := ⟨(1/2:ℝ), by constructor <;> norm_num⟩
  have e := h (fun _ => 0) (fun i => if i = 0 then 0 else m) (by simp)
  change (0:ℝ) * (1 - 0) = (1/2:ℝ) * (1 - 1/2) at e
  norm_num at e

theorem retained : ¬ degenerate wave := by
  intro d
  apply variesLast
  intro t s e
  apply (lastCoordinate (n:=1) wave).mp d
  intro i
  rw [Subsingleton.elim i 0]
  exact e

theorem swapped : degenerate (wave.comp (show C(Box 2,Box 2) from
    ⟨fun t i => t (if i = 0 then 1 else 0),continuous_pi fun _ => continuous_apply _⟩)) := by
  apply (lastCoordinate (n:=1) _).mpr
  intro t s e
  exact ignoresFirst _ _ (e 0)

/-- Even filtration 2 for the identity map admits a cochain detecting wave. -/
theorem detected : ∃ z : Raw (TopCat.of ℝ) 2, z ∈ normalized (TopCat.of ℝ) 2 ∧
    z ∈ F (X:=TopCat.of ℝ) (B:=TopCat.of ℝ) (ContinuousMap.id ℝ) (0 : ℝ) 2 2 ∧
    z wave = 1 := by
  classical
  let z : Raw (TopCat.of ℝ) 2 := fun u => if u = wave then 1 else 0
  have norm : z ∈ normalized (TopCat.of ℝ) 2 := by
    intro u hu
    exact if_neg (show u ≠ wave from fun eq => retained (eq ▸ hu))
  refine ⟨z,norm,?_,if_pos rfl⟩
  intro u _ hu
  rcases hu with d|⟨k,hk,h⟩
  · exact norm u d
  apply if_neg
  intro eq
  subst u
  apply variesLast
  intro t s e
  apply h
  intro j hj
  have je : j = 0 := by omega
  rw [je]
  exact e

#print Standard.degenerate
#print axioms noZeroCube
#print axioms lastCoordinate
#print axioms ordinary
#print axioms filtered
#print axioms vertices
#print axioms ignoresFirst
#print axioms variesLast
#print axioms retained
#print axioms swapped
#print axioms detected
end SerreConvention
