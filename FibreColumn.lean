import ProductLaws
namespace R6.FibreColumn
open TensorProduct TensorSlice FilteredPage FilteredDGA PageProduct PageOperator
open MultiplicativePage
noncomputable section
variable {k C A B : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (G : Degrees S)

def EvenSign : Prop := ∀ (m : ℕ), Even m → ∀ x, M.sign (G.pick m x) = G.pick m x

theorem parity (ev : EvenSign M G) (m : ℕ) (hm : Even m) (u : E S 2 0)
    (hu : inc S 2 0 u ∈ vertical G 2 m) :
    PageOperator.sign 2 M (inc S 2 0 u) = inc S 2 0 u := by
  obtain ⟨z,rfl⟩ := FilteredPage.onto S 2 0 u
  have h := (fixed G 2 m (atom S 2 0 z)).mp hu
  change PageOperator.sign 2 M (atom S 2 0 z) = atom S 2 0 z
  rw [← h]
  unfold vert PageOperator.sign
  rw [applyOp,applyOp]
  apply congrArg
  apply Subtype.ext
  change M.sign (G.pick (0+(m:ℤ)) z.val) = G.pick (0+(m:ℤ)) z.val
  rw [zero_add,ev m hm]

variable [CommRing A] [Algebra k A] [Ring B] [Algebra k B]

structure Chart (B : Type) [Ring B] [Algebra k B] (W : ℤ → Submodule k A) where
  e : B ⊗[k] A ≃ₐ[k] (page M G 0).E
  vertical : ∀ b z, e z ∈ (page M G 0).V b ↔ z ∈ layer B (W b)
  fibre : A ≃ₗ[k] E S 2 0
  column : ∀ x, e (1 ⊗ₜ[k] x) = inc S 2 0 (fibre x)

def second {W : ℤ → Submodule k A} (ev : EvenSign M G) (H : Chart M G B W) :
    Meier.Second B W (page M G 0) where
  e := H.e
  vertical := H.vertical
  additive := fun x y => map_add (PageOperator.sign 2 M) x y
  parity := by
    intro m hm x hx
    have h := (H.vertical m (1 ⊗ₜ[k] x)).mpr (TensorSlice.member (1:B) hx)
    rw [H.column] at h ⊢
    exact parity M G ev m hm (H.fibre x) h
end
end R6.FibreColumn
