import CycleGenerators
namespace R6.ProductLaws
open FilteredPage FilteredDGA PageProduct PageOperator SerrePage FilteredMeier
open MultiplicativePage CycleGenerators
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (G : Degrees S) (n : ℕ)

theorem one : transfer M G n 1 = 1 :=
  CycleGenerators.image M G n 0 (PageRing.unitZ M (height n+1))

theorem multiplicative (x y : Cy M G n) :
    transfer M G n (x*y) = transfer M G n x * transfer M G n y := by
  induction x using generate M G n with
  | zero => simp
  | add a b ha hb => rw [add_mul,map_add,ha,hb,map_add,add_mul]
  | pure p u =>
    induction y using generate M G n with
    | zero => simp
    | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
    | pure q v =>
      rw [genMul]
      refine Eq.trans (CycleGenerators.image M G n _ _) ?_
      change _ = PageProduct.mul M (height n+1) (transfer M G n (gen M G n p u))
        (transfer M G n (gen M G n q v))
      exact (multiply M (height n+1) p q u v).symm.trans
        (congrArg₂ (fun a b => PageProduct.mul M (height n+1) a b)
          (CycleGenerators.image M G n p u).symm (CycleGenerators.image M G n q v).symm)

theorem onto : Function.Surjective (transfer M G n) := by
  intro y
  change Total S (height n+1) at y
  change ∃ x : Cy M G n, (transfer M G n x : Total S (height n+1)) = y
  induction y using PageRing.atoms with
  | zero => exact ⟨0,map_zero _⟩
  | pure p u => exact ⟨_,CycleGenerators.image M G n p u⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,(map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)⟩

theorem natural (L : ℤ → Op S) (x : Cy M G n) :
    ∃ z : Cy M G n, z.val = op L (height n) x.val ∧
      transfer M G n z = op L (height n+1) (transfer M G n x) := by
  induction x using generate M G n with
  | zero =>
    refine ⟨0, (map_zero _).symm,?_⟩
    rw [map_zero,map_zero]
  | add a b ha hb =>
    obtain ⟨u,hu,eu⟩ := ha
    obtain ⟨v,hv,ev⟩ := hb
    refine ⟨u+v,?_,?_⟩
    · exact (congrArg₂ (· + ·) hu hv).trans (map_add _ _ _).symm
    · rw [map_add,eu,ev,map_add,map_add]
  | pure p u =>
    let v := actZ (L p) (height n+1) p u
    refine ⟨gen M G n p v,?_,?_⟩
    · exact (applyOp (height n) p L (FilteredPassage.forget S _ _ u)).symm
    · exact (CycleGenerators.image M G n p v).trans
        ((applyOp (height n+1) p L u).symm.trans
          (congrArg (op L (height n+1)) (CycleGenerators.image M G n p u).symm))

theorem transport (L : ℤ → Op S) (x : Cy M G n) (h : op L (height n) x.val = x.val) :
    op L (height n+1) (transfer M G n x) = transfer M G n x := by
  obtain ⟨z,hz,he⟩ := natural M G n L x
  exact he.symm.trans (congrArg _ (Subtype.ext (hz.trans h)))

theorem verticalImage (b : ℤ) (y : (page M G (n+1)).E) :
    y ∈ (page M G (n+1)).V b ↔
      ∃ z : Cy M G n, z.val ∈ (page M G n).V b ∧ transfer M G n z = y := by
  let L := fun i => degree G (i+b)
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := onto M G n y
    obtain ⟨z,hz,he⟩ := natural M G n L x
    refine ⟨z,?_,he.trans ((fixed G (height n+1) b _).mp hy)⟩
    apply (fixed G (height n) b _).mpr
    exact (congrArg (vert G (height n) b) hz).trans
      ((idem (height n) G b x.val).trans hz.symm)
  · rintro ⟨x,hx,rfl⟩
    exact (fixed G (height n+1) b _).mpr
      (transport M G n L x ((fixed G (height n) b _).mp hx))

def products : TotalPassage.Products (columns M G n) (columns M G (n+1)) where
  one := one M G n
  mul := multiplicative M G n
  vertical := verticalImage M G n
  parity := transport M G n (fun _ => parity M)
end
end R6.ProductLaws
