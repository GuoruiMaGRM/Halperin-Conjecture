import Standard.Monodromy
noncomputable section
namespace Standard.Coeff
open Based
open scoped TensorProduct
variable {B : TopCat.{0}} {b : B} {M : Type} [AddCommGroup M] [Module ℚ M]
  {T : System b M} {i : ℕ} {E : Type} [AddCommGroup E] [Module ℚ E]
/-- An isomorphism from local coefficient cohomology to E, in inverse
direction to Serre II §8 Proposition 6, expressed on cocycles. -/
structure Identification (T : System b M) (i : ℕ) (E : Type) [AddCommGroup E] [Module ℚ E] where
  send : localCycles T i →ₗ[ℚ] E
  onto : Function.Surjective send
  kernel : ∀ a, send a = 0 ↔ localExact T i a.val

variable [Module.Finite ℚ M] (h : SimplyConnectedSpace B) (A : Identification T i E)
def change (h : SimplyConnectedSpace B) (T : System b M) (i : ℕ) :
    cycles b M i ≃ₗ[ℚ] localCycles T i := LinearEquiv.ofEq _ _ (reduce T i h)
def sendC (h : SimplyConnectedSpace B) (A : Identification T i E) :=
  A.send.comp (change h T i).toLinearMap
include h A in
theorem kernel :
    LinearMap.ker (sendC h A) = LinearMap.ker (classes b M i) := by
  ext a
  rw [relation,LinearMap.mem_ker,sendC,LinearMap.comp_apply,A.kernel,exactIff _ _ h]
  rfl
def identify (h : SimplyConnectedSpace B) (A : Identification T i E) : H b M i ≃ₗ[ℚ] E :=
  (Submodule.quotEquivOfEq _ _ (kernel h A).symm).trans
    ((sendC h A).quotKerEquivOfSurjective (A.onto.comp (change h T i).surjective))
def block (h : SimplyConnectedSpace B) (A : Identification T i E) :
    HV b i ⊗[ℚ] M ≃ₗ[ℚ] E := (tensor b M i).trans (identify h A)
include h A in
theorem blockPure (a : ZV b i) (v : M) :
    block h A ((RV b i).mkQ a ⊗ₜ[ℚ] v) =
      A.send (change h T i (pureCycle b M i a v)) := by
  rw [block,LinearEquiv.trans_apply,pureTensor]
  rfl
end Standard.Coeff
