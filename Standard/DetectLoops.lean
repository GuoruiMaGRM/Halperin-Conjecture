import Standard.LocalTrivial
noncomputable section
namespace Standard.Based
open CategoryTheory
variable {B : TopCat.{0}}
def shiftPath (o : FundamentalGroupoid B) {a b : FundamentalGroupoid B}
    (p : a ⟶ b) : (o ⟶ a) ≃ (o ⟶ b) where
  toFun r := r ≫ p
  invFun r := r ≫ Groupoid.inv p
  left_inv r := by simp
  right_inv r := by simp
/-- The represented path system detects equality of any two paths. -/
theorem detects (h : ConstantSystems B) (c : PathConnectedSpace B) :
    SimplyConnectedSpace B := by
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨c,?_⟩
  intro x y
  let o : FundamentalGroupoid B := ⟨x⟩
  let t : FundamentalGroupoid B := ⟨y⟩
  obtain ⟨e,_,nat,_⟩ := h (fun a => o ⟶ a) (fun p => shiftPath o p)
    (fun a => Equiv.ext fun u => Category.comp_id u)
    (fun a b d p q => Equiv.ext fun u => (Category.assoc u p q).symm) o
  change Subsingleton (o ⟶ t)
  constructor
  intro p q
  have he := DFunLike.congr_fun ((nat o t p).trans (nat o t q).symm) (𝟙 o)
  apply (e t).injective
  change e t (𝟙 o ≫ p) = e t (𝟙 o ≫ q) at he
  simpa using he
end Standard.Based
