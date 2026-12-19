import CanonicalEdge
namespace R6.EdgeCriterion
open FilteredPage FilteredPassage CanonicalEdge
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]
    (S : Data k C)

theorem negative (r p : ℤ) (hp : p < 0) (x : E S r p) : x = 0 := by
  obtain ⟨z,rfl⟩ := onto S r p x
  apply (FilteredPage.trivial S r p z).mpr
  exact ⟨0,zero_mem _,S.anti (show p+1 ≤ 0 by omega) (full S _)⟩

theorem injective (r : ℤ) (hr : 0 < r) :
    Function.Injective (passage S r 0) := by
  intro x y h
  rw [← sub_eq_zero,← map_sub,boundary] at h
  obtain ⟨u,hu⟩ := h
  rw [negative S r (0-r) (by omega) u,map_zero] at hu
  exact sub_eq_zero.mp (Subtype.ext hu.symm)

def restrict (n : ℕ) : Z S (n+2) 0 →ₗ[k] Z S 2 0 :=
  (Z S (n+2) 0).subtype.codRestrict _ fun x =>
    ⟨x.property.1,S.anti (show (0:ℤ)+2 ≤ 0+(n+2) by omega) x.property.2⟩

theorem obstruction (ontoEdge : Function.Surjective (edge S)) (n : ℕ) :
    outD S (n+2) 0 = 0 := by
  let r : ℤ := n+2
  apply LinearMap.ext
  intro u
  obtain ⟨x,rfl⟩ := onto S r 0 u
  obtain ⟨a,ha⟩ := ontoEdge (cl S 2 0 (restrict S n x))
  obtain ⟨z,rfl⟩ := (exacts S).mkQ_surjective a
  change cl S 2 0 (closed S z) = cl S 2 0 (restrict S n x) at ha
  have h := sub_eq_zero.mpr ha.symm
  rw [← map_sub,FilteredPage.trivial] at h
  obtain ⟨y,_,hy⟩ := h
  change x.val - z.val - S.D y ∈ S.F (0+1) at hy
  apply (FilteredPage.trivial S r (0+r) (onZ S rfl x)).mpr
  rw [add_sub_cancel_right]
  refine ⟨_,hy,?_⟩
  change S.D x.val - S.D (x.val-z.val-S.D y) ∈ S.F (0+r+1)
  rw [map_sub,map_sub,S.sq,LinearMap.mem_ker.mp z.property,sub_zero,sub_zero,sub_self]
  exact zero_mem _

theorem criterion (bound : Bounded S) :
    Function.Surjective (edge S) ↔ NoOut S :=
  ⟨obstruction S,fun h => surjective S h bound⟩

/-- Degree cutoffs for a direct sum in the first quadrant. -/
structure Truncation where
  cut : ℕ → C →ₗ[k] C
  finite : ∀ x, ∃ n, cut n x = x
  keeps : ∀ n y, y ∈ S.F 1 → cut n y ∈ S.F 1
  shift : ∀ n y, S.D (cut n y) = cut (n+1) (S.D y)
  quadrant : ∀ (n : ℕ) y, y ∈ S.F (n+2) → cut (n+1) y = 0

theorem bounded (T : Truncation S) : Bounded S := by
  intro x
  obtain ⟨n,h⟩ := T.finite x.val
  exact ⟨n,T.cut n,T.cut (n+1),h,T.keeps n,T.shift n,T.quadrant n⟩

theorem uniform (n : ℕ) (h : S.F (n+2) = ⊥) : Bounded S := by
  intro x
  exact ⟨n,LinearMap.id,LinearMap.id,rfl,fun _ hy => hy,fun _ => rfl,
    fun y hy => by simpa [h] using hy⟩
end
end R6.EdgeCriterion
