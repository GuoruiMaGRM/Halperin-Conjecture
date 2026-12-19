import C7Stage
import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace R6.C7
open Matrix Polynomial
noncomputable section
variable {K R I J : Type} [Field K] [CommRing R] [IsDomain R] [Fintype I]

theorem tests (w : J → I → K) :
    ∃ (T : Type) (_ : Fintype T) (r : T → J), LinearIndependent K (w ∘ r) ∧
    ∀ u : I → K, (∀ i, ∑ j, w (r i) j * u j = 0) → ∀ l, ∑ j, w l j * u j = 0 := by
  classical
  obtain ⟨T,r,_,sp,li⟩ := exists_linearIndependent' K w
  letI := li.finite
  letI := Fintype.ofFinite T
  refine ⟨T,inferInstance,r,li,?_⟩
  intro u eq l
  have mem : w l ∈ Submodule.span K (Set.range (w ∘ r)) := by
    rw [sp]; exact Submodule.subset_span ⟨l,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
  rw [← hc]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,eq,mul_zero,Finset.sum_const_zero]

theorem restrictRows (w : I → J → K) (li : LinearIndependent K w)
    {T : Type} [Fintype T] (r : T → J)
    (test : ∀ u : I → K, (∀ i, ∑ j, w j (r i)*u j = 0) → ∀ l, ∑ j, w j l*u j = 0) :
    LinearIndependent K (fun i t => w i (r t)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp li
  ext l
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm (c _)]
  apply test c _ l
  intro i
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm (c _)]
    using congrFun hc i

theorem minor (w : J → I → R) :
    ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T) (r : T → J) (c : T ↪ I),
      (Matrix.of (fun i j => w (r i) (c j))).det ≠ 0 ∧
      ∀ u : I → R, (∀ i, ∑ j, w (r i) j * u j = 0) → ∀ l, ∑ j, w l j * u j = 0 := by
  classical
  let F := FractionRing R
  let f := algebraMap R F
  let v := fun l i => f (w l i)
  obtain ⟨T,ft,r,li,test⟩ := tests v
  obtain ⟨U,fu,s,lc,tc⟩ := tests (fun i t => v (r t) i)
  have sr := restrictRows (v ∘ r) li s tc
  have card : Fintype.card T = Fintype.card U :=
    le_antisymm ((Pi.basisFun F U).card_le_card_of_linearIndependent sr)
      ((Pi.basisFun F T).card_le_card_of_linearIndependent lc)
  let e := Fintype.equivOfCardEq card
  have inj : Function.Injective s := by
    intro a b h
    exact lc.injective (by simp only [Function.comp_apply,h])
  let c : T ↪ I := ⟨s ∘ e,inj.comp e.injective⟩
  refine ⟨T,ft,inferInstance,r,c,?_,?_⟩
  · let M := Matrix.of (fun i j => w (r i) (c j))
    have l : LinearIndependent F (f.mapMatrix M).col := lc.comp e e.injective
    intro eq
    have z : (f.mapMatrix M).det = 0 := by rw [← RingHom.map_det,show M.det = 0 from eq,map_zero]
    obtain ⟨x,nx,hx⟩ := exists_mulVec_eq_zero_iff.mpr z
    exact nx (mulVec_injective_iff.mpr l (hx.trans (mulVec_zero _).symm))
  · intro u h l
    apply IsFractionRing.injective R F
    change f _ = f 0
    rw [map_sum,map_zero]
    simp only [map_mul]
    apply test (f ∘ u) _ l
    intro i
    simpa only [Function.comp_apply,v,map_sum,map_mul,map_zero] using congrArg f (h i)

theorem minorDeg {A : Type} [CommRing A] [DecidableEq I] (M : Matrix I I A[X]) (d : ℕ) (a : I → ℕ)
    (entry : ∀ i j, d*(M i j).natDegree ≤ a j) :
    d*M.det.natDegree ≤ ∑ i, a i := by
  rw [Matrix.det_apply']
  let term := fun σ : Equiv.Perm I =>
    ((Equiv.Perm.sign σ : ℤ) : A[X]) * ∏ i, M (σ i) i
  obtain ⟨σ,_,hσ⟩ := Finset.exists_max_image Finset.univ
    (fun s => (term s).natDegree) Finset.univ_nonempty
  apply le_trans (Nat.mul_le_mul_left d (natDegree_sum_le_of_forall_le _ term hσ))
  have deg : (term σ).natDegree ≤ ∑ i, (M (σ i) i).natDegree := by
    unfold term
    apply le_trans natDegree_mul_le
    simpa using (natDegree_prod_le Finset.univ (fun i => M (σ i) i))
  apply le_trans (Nat.mul_le_mul_left d deg)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => entry (σ i) i)
end
end R6.C7
