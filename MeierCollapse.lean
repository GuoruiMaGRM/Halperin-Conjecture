import MeierDifferential
namespace R6.MeierCollapse
open TensorProduct SerrePage MeierDifferential
noncomputable section
variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    {G : ℤ → Submodule k A}
    {P : (n : ℕ) → Page k n} (T : ∀ n, Passage (P n) (P (n+1)))
    (C : Chart B G (P 0)) (unit : (1:A) ∈ G 0) (neg : ∀ b, b < 0 → G b = ⊥)
    (rigid : Rigid G)

def charts : ∀ n, Chart B G (P n)
  | 0 => C
  | n+1 =>
    let prev := charts n
    advance prev (T n) (MeierDifferential.zero prev unit neg rigid)

include T C unit neg rigid in
theorem collapse (n : ℕ) : (P n).d = 0 :=
  MeierDifferential.zero (charts T C unit neg rigid n) unit neg rigid

/-- Each term is a cycle and its class is the next term. -/
def Permanent (x : (P 0).E) : Prop :=
  ∃ z : ∀ n, (P n).E, z 0 = x ∧ ∀ n, ∃ hz : (P n).d (z n) = 0,
    (T n).cls ⟨z n,hz⟩ = z (n+1)

include T C unit neg rigid in
theorem permanent (x : (P 0).E) : Permanent T x := by
  obtain ⟨v,rfl⟩ := C.e.surjective x
  refine ⟨fun n => (charts T C unit neg rigid n).e v,?_,?_⟩
  · rfl
  intro n
  refine ⟨by rw [collapse T C unit neg rigid n]; rfl,?_⟩
  rfl

/-- The part of the edge-image theorem needed for surjectivity. -/
def EdgeImage {H : Type} (edge : H → A) : Prop :=
  ∀ x : A, Permanent T (C.e (1 ⊗ₜ[k] x)) → x ∈ Set.range edge

include unit neg rigid in
theorem onto {H : Type} (edge : H → A) (image : EdgeImage T C edge) :
    Function.Surjective edge :=
  fun x => image x (permanent T C unit neg rigid _)
end
end R6.MeierCollapse
