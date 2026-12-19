import Statements
namespace R6.TensorSlice
open TensorProduct
noncomputable section
variable {k B A : Type} [Field k] [Ring B] [CommRing A] [Algebra k B] [Algebra k A]

def slice (l : B →ₗ[k] k) : B ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap.comp (TensorProduct.map l LinearMap.id)

theorem pure (l : B →ₗ[k] k) (b : B) (x : A) :
    slice l (b ⊗ₜ[k] x) = l b • x := by simp [slice]

theorem separate (z : B ⊗[k] A) (h : ∀ l : B →ₗ[k] k, slice l z = 0) : z = 0 := by
  classical
  let I := Module.Free.ChooseBasisIndex k B
  let e := Module.Free.chooseBasis k B
  have aux (t : B ⊗[k] A) : ∃ s : Finset I, ∀ u : Finset I, s ⊆ u →
      (∑ i ∈ u, e i ⊗ₜ[k] slice (e.coord i) t) = t := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅,by simp⟩
    | tmul b x =>
      refine ⟨(e.repr b).support,?_⟩
      intro u hu
      simp only [pure,Basis.coord_apply,← smul_tmul,← sum_tmul]
      have eq : (∑ i ∈ u, (e.repr b) i • e i) = b := by
        rw [← Finset.sum_subset hu (by
          intro i _ hi
          have hi0 : (e.repr b) i = 0 := by
            by_contra hne
            exact hi (Finsupp.mem_support_iff.mpr hne)
          rw [hi0,zero_smul])]
        exact e.linearCombination_repr b
      rw [eq]
    | add x y hx hy =>
      obtain ⟨s,hs⟩ := hx
      obtain ⟨t,ht⟩ := hy
      refine ⟨s ∪ t,?_⟩
      intro u hu
      simp only [map_add,tmul_add,Finset.sum_add_distrib,
        hs u (Finset.subset_union_left.trans hu),ht u (Finset.subset_union_right.trans hu)]
  obtain ⟨s,hs⟩ := aux z
  simpa only [h,tmul_zero,Finset.sum_const_zero] using (hs s (Finset.Subset.refl _)).symm

theorem right (l : B →ₗ[k] k) (z : B ⊗[k] A) (x : A) :
    slice l (z * (1 ⊗ₜ[k] x)) = slice l z * x := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b y => rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,pure,pure,smul_mul_assoc]
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul]

theorem left (l : B →ₗ[k] k) (z : B ⊗[k] A) (x : A) :
    slice l ((1 ⊗ₜ[k] x) * z) = x * slice l z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b y => rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,pure,pure,mul_smul_comm]
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]

def layer (B : Type) [Ring B] [Algebra k B] (U : Submodule k A) : Submodule k (B ⊗[k] A) :=
  Submodule.span k {z | ∃ b : B, ∃ x ∈ U, z = b ⊗ₜ[k] x}

theorem member (b : B) {U : Submodule k A} {x : A} (hx : x ∈ U) :
    b ⊗ₜ[k] x ∈ layer B U := Submodule.subset_span ⟨b,x,hx,rfl⟩

theorem project (l : B →ₗ[k] k) {U : Submodule k A} {z : B ⊗[k] A}
    (hz : z ∈ layer B U) : slice l z ∈ U := by
  suffices layer B U ≤ U.comap (slice l) from this hz
  apply Submodule.span_le.mpr
  rintro _ ⟨b,x,hx,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,pure]
  exact U.smul_mem _ hx
end
end R6.TensorSlice
