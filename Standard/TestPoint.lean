import Mathlib.LinearAlgebra.Dimension.Finite
import Standard.Cubes
namespace Standard
noncomputable section

def constant (X : TopCat.{0}) (a : ℚ) : cycles X 0 := by
  refine ⟨fun _ => a, ?_, LinearMap.mem_ker.mpr ?_⟩
  · rintro _ ⟨i,_⟩
    exact Fin.elim0 i
  · ext u
    simp [delta]

theorem constant_nonzero (X : TopCat.{0}) (x : X) : cls (constant X 1) ≠ 0 := by
  intro h
  have hc : (constant X 1).val = 0 := (cls_eq_zero _).mp h
  exact one_ne_zero (congrFun hc (ContinuousMap.const _ x) : (1 : ℚ) = 0)

abbrev pt := TopCat.of Unit

def pointIso : ℚ ≃ₗ[ℚ] H pt 0 := by
  let f : ℚ →ₗ[ℚ] H pt 0 :=
    { toFun := fun a => cls (constant pt a)
      map_add' := by
        intro a b
        change (rel pt 0).mkQ _ = (rel pt 0).mkQ _ + (rel pt 0).mkQ _
        rw [← map_add]
        rfl
      map_smul' := by
        intro a b
        change (rel pt 0).mkQ _ = a • (rel pt 0).mkQ _
        rw [← map_smul]
        rfl }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a h
    have ha : (constant pt a).val = 0 := (cls_eq_zero _).mp h
    exact congrFun ha (ContinuousMap.const _ ())
  · intro x
    obtain ⟨z,rfl⟩ := (rel pt 0).mkQ_surjective x
    refine ⟨z.val (ContinuousMap.const _ ()),?_⟩
    change cls _ = cls z
    congr 1

theorem pointHigher (n : ℕ) : Subsingleton (H pt (n+1)) := by
  have h (x : H pt (n+1)) : x = 0 := by
    obtain ⟨z,rfl⟩ := (rel pt (n+1)).mkQ_surjective x
    have hz : z = 0 := by
      apply Subtype.ext
      funext u
      exact z.property.1 u ⟨Fin.last n, Fin.le_last, fun _ _ _ => Subsingleton.elim _ _⟩
    rw [hz,map_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem pointEuler : euler pt = 1 := by
  unfold euler
  rw [finsum_eq_single _ 0]
  · rw [← pointIso.finrank_eq]
    simp
  · rintro (_|n) h
    · exact (h rfl).elim
    · letI := pointHigher n
      simp [Module.finrank_zero_of_subsingleton]
end
theorem pointPi (x : pt) (i : ℕ) : Subsingleton (ratPi pt x i) := by
  letI : Subsingleton (Additive (HomotopyGroup.Pi (i+2) pt x)) := by
    change Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin (i+2)) x))
    refine ⟨fun a b => Quotient.inductionOn₂ a b ?_⟩
    intro u v
    rw [show u = v from GenLoop.ext _ _ (fun _ => Subsingleton.elim _ _)]
  unfold ratPi
  infer_instance

theorem pointElliptic : elliptic pt := by
  refine ⟨?_,⟨?_,1,?_⟩,?_⟩
  · change SimplyConnectedSpace Unit
    infer_instance
  · rintro (_|i)
    · exact Module.Finite.of_surjective pointIso.toLinearMap pointIso.surjective
    · letI := pointHigher i
      infer_instance
  · rintro (_|i) h
    · omega
    · exact pointHigher i
  · intro x
    refine ⟨?_,0,fun i _ => pointPi x i⟩
    intro i
    letI := pointPi x i
    infer_instance
end Standard
