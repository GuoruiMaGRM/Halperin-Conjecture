import Standard.SerreEight
import Standard.Shift
import Standard.SerreBridge
noncomputable section
namespace Standard.SerreEight
open R6.SerreSpaces Based DirectSum
open scoped TensorProduct
variable {f : Fibration} {x : fibre f} {T : Systems f x} (h : SimplyConnectedSpace f.base)
  (A : PropositionSix f x T) (fin : ∀ q, Module.Finite ℚ (HV x q)) (p : PathConnectedSpace (fibre f))

def rows (h : SimplyConnectedSpace f.base) (A : PropositionSix f x T)
    (fin : ∀ q, Module.Finite ℚ (HV x q)) :
    (DirectSum (ℕ × ℕ) fun d => HV f.b d.1 ⊗[ℚ] HV x d.2) ≃ₗ[ℚ] Shift.Quad (Page f x) :=
  LinearEquiv.ofBijective
    (lmap fun d : ℕ × ℕ => (identify h A fin d.1 d.2).toLinearMap)
    ⟨(lmap_injective _).mpr fun d => (identify h A fin d.1 d.2).injective,
     (lmap_surjective _).mpr fun d => (identify h A fin d.1 d.2).surjective⟩

def assemble (h : SimplyConnectedSpace f.base) (A : PropositionSix f x T)
    (fin : ∀ q, Module.Finite ℚ (HV x q)) (p : PathConnectedSpace (fibre f)) :
    TT (basePoint f) (fibrePoint f x p) ≃ₗ[ℚ] Vertex.sumV f.p x.val 2 :=
  ((TensorProduct.directSum ℚ ℚ (HV f.b) (HV x)).trans (rows h A fin)).trans
    (Shift.equiv (Page f x) (negative f x))

include h A fin p
theorem pure (i q : ℕ) (a : HV f.b i) (v : HV x q) :
    assemble h A fin p (inG (basePoint f) i a ⊗ₜ[ℚ] inG (fibrePoint f x p) q v) =
      Vertex.put f.p x.val 2 i (i+q) (identify h A fin i q (a ⊗ₜ[ℚ] v)) := by
  unfold assemble inG basePoint fibrePoint rows
  simp only [LinearEquiv.trans_apply,TensorProduct.directSum_lof_tmul_lof,
    LinearEquiv.ofBijective_apply,lmap_lof,LinearEquiv.coe_coe]
  exact Shift.compute (Page f x) i q _

omit p in
theorem generate (i n : ℕ) (P : Page f x i n → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (simple : ∀ q (e : i+q=n) (a : ZV f.b i) (v : ZV x q),
      P (e ▸ identify h A fin i q ((RV f.b i).mkQ a ⊗ₜ[ℚ] (RV x q).mkQ v)))
    (z : Page f x i n) : P z := by
  by_cases hi : i ≤ n
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨u,rfl⟩ := (identify h A fin i q).surjective z
    induction u using TensorProduct.induction_on with
    | zero => rwa [map_zero]
    | add a b ha hb => rw [map_add];exact add _ _ ha hb
    | tmul a v =>
      obtain ⟨r,rfl⟩ := (RV f.b i).mkQ_surjective a
      obtain ⟨s,rfl⟩ := (RV x q).mkQ_surjective v
      exact simple q rfl r s
  · rw [negative f x i n (by omega) z]
    exact zero

theorem graded (i n : ℕ) :
    (bi (basePoint f) (fibrePoint f x p) i n).map (assemble h A fin p).toLinearMap =
      LinearMap.range (Vertex.put f.p x.val 2 i n) := by
  unfold bi
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨a,q,rfl,v,rfl⟩,rfl⟩
    exact ⟨_,(pure h A fin p i q a v).symm⟩
  · rintro _ ⟨a,rfl⟩
    refine generate h A fin i n (fun z => Vertex.put f.p x.val 2 i n z ∈ _) ?_ ?_ ?_ a
    · simp
    · intro u v hu hv
      rw [map_add];exact Submodule.add_mem _ hu hv
    · rintro q rfl u v
      apply Submodule.subset_span
      exact ⟨_,⟨_,q,rfl,_,rfl⟩,pure h A fin p i q ((RV f.b i).mkQ u) ((RV x q).mkQ v)⟩
end Standard.SerreEight
