import Standard.SerreEight
noncomputable section
namespace Standard.Coeff
open Filtration
variable {B : TopCat.{0}} {b : B} {M E : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup E] [Module ℚ E] {i : ℕ} (T : System b M)

def cob (i : ℕ) : Submodule ℚ (localCycles T i) where
  carrier := {a | localExact T i a.val}
  zero_mem' := by
    cases i with
    | zero => exact fun _ _ => rfl
    | succ n => exact ⟨0,fun _ _ => rfl, fun u hu => by simp [twist]⟩
  add_mem' := by
    intro a d ha hd
    cases i with
    | zero =>
      intro u hu
      exact (congrArg₂ (· + ·) (ha u hu) (hd u hu)).trans (zero_add _)
    | succ n =>
      obtain ⟨g,hg,eg⟩ := ha
      obtain ⟨f,hf,ef⟩ := hd
      refine ⟨g+f,fun u hu => by simp [hg u hu,hf u hu],?_⟩
      intro u hu
      change _ = a.val u + d.val u
      rw [← eg u hu,← ef u hu]
      simp only [twist,Pi.add_apply,map_add,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_sub_add_comm,smul_add]
  smul_mem' := by
    intro r a ha
    cases i with
    | zero =>
      intro u hu
      exact (congrArg (r • ·) (ha u hu)).trans (smul_zero r)
    | succ n =>
      obtain ⟨g,hg,eg⟩ := ha
      refine ⟨r • g,fun u hu => by simp [hg u hu],?_⟩
      intro u hu
      change _ = r • a.val u
      rw [← eg u hu]
      simp only [twist,Pi.smul_apply,map_smul,← smul_sub,Finset.smul_sum,smul_comm r]

abbrev LocalH (i : ℕ) := localCycles T i ⧸ cob T i

variable {T}
variable (K : Submodule ℚ (localCycles T i))
  (hk : ∀ z : localCycles T i, z ∈ K ↔ localExact T i z.val)
include hk in
def toLean (e : E ≃ₗ[ℚ] (localCycles T i ⧸ K)) : Identification T i E where
  send := e.symm.toLinearMap.comp K.mkQ
  onto := e.symm.surjective.comp K.mkQ_surjective
  kernel := by
    intro a
    change e.symm (K.mkQ a) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact (Submodule.Quotient.mk_eq_zero K).trans (hk a)
include hk in
theorem reverse (e : E ≃ₗ[ℚ] (localCycles T i ⧸ K)) (a : localCycles T i) :
    e ((toLean K hk e).send a) = K.mkQ a := e.apply_symm_apply _
theorem unbased (A : Identification T i E) (a d : localCycles T i)
    (h : ∀ u, Filtration.based b u → a.val u = d.val u) : A.send a = A.send d := by
  rw [← sub_eq_zero, ← map_sub, A.kernel]
  cases i with
  | zero => exact fun u hu => sub_eq_zero.mpr (h u hu)
  | succ i =>
    refine ⟨0,fun _ _ => rfl,?_⟩
    intro u hu
    change twist T i 0 u hu = a.val u - d.val u
    simp [twist,h u hu]

def descent (e : E ≃ₗ[ℚ] LocalH T i) : Identification T i E :=
  toLean (cob T i) (fun _ => Iff.rfl) e

theorem descentClass (e : E ≃ₗ[ℚ] LocalH T i) (a : localCycles T i) :
    e ((descent e).send a) = (cob T i).mkQ a :=
  reverse (cob T i) (fun _ => Iff.rfl) e a
end Standard.Coeff
