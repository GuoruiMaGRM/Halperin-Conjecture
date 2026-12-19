import SecondLinear
namespace R6.SecondVertical
open TensorProduct TensorSlice ScalarRows FirstCoefficients FilteredPage PageProduct PageOperator
open MultiplicativePage SecondLinear
noncomputable section
variable {k A B C I : Type} [Field k] [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    [Ring C] [Algebra k C] [Fintype I] [DecidableEq I]
    {S : Data k C} {R : Rows k} {e : Basis I k A} {F : First S R e}
    {G : Degrees S} {W : ℤ → Submodule k A}

structure Picks (G : Degrees S) (F : First S R e) (W : ℤ → Submodule k A) where
  π : ℤ → A →ₗ[k] A
  range : ∀ b x, π b x ∈ W b
  fixes : ∀ b x, x ∈ W b → π b x = x
  action : ∀ p b x, act (degree G (p+b)) 1 p (F.L p x) = F.L p (fun t => π b (x t))

variable (P : Picks G F W) (T : Base R B)

def project (b : ℤ) : B ⊗[k] A →ₗ[k] B ⊗[k] A := TensorProduct.map LinearMap.id (P.π b)

omit [DecidableEq I] in
theorem fixedLayer (b : ℤ) (z : B ⊗[k] A) :
    project P b z = z ↔ z ∈ layer B (W b) := by
  constructor
  · intro h
    rw [← h]
    clear h
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add a c ha hc => rw [map_add]; exact Submodule.add_mem _ ha hc
    | tmul a x =>
      rw [project,TensorProduct.map_tmul]
      exact member _ (P.range b x)
  · intro h
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u,x,hx,rfl⟩ := hz
      rw [project,TensorProduct.map_tmul,LinearMap.id_apply,P.fixes b _ hx]
    | zero => exact map_zero _
    | add a c _ _ ha hc => rw [map_add,ha,hc]
    | smul a c _ hc => rw [map_smul,hc]

theorem columnAct (p b : ℤ) (x : ScalarRows.Z R p) (v : A) :
    act (degree G (p+b)) 2 p (column F p (cls R p x ⊗ₜ[k] v)) =
    column F p (cls R p x ⊗ₜ[k] P.π b v) := by
  rw [FirstCoefficients.compute,FirstCoefficients.compute]
  apply ColumnPassage.operator 1 p
  refine (P.action p b (ConstantCup.coeff x.val v)).trans ?_
  change F.L p _ = F.L p (ConstantCup.coeff x.val (P.π b v))
  apply congrArg
  funext t
  exact map_smul (P.π b) (x.val t) v

theorem commute (b : ℤ) (z : B ⊗[k] A) :
    vert G 2 b (total T F z) = total T F (project P b z) := by
  induction z using SecondLinear.generate T with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure p x v =>
    rw [project,TensorProduct.map_tmul,LinearMap.id_apply,evaluate,evaluate,
      ColumnPassage.incOp,columnAct P]

include P in
theorem vertical (b : ℤ) (z : B ⊗[k] A) :
    total T F z ∈ MultiplicativePage.vertical G 2 b ↔ z ∈ layer B (W b) := by
  rw [fixed,commute P,(total T F).injective.eq_iff,fixedLayer P]
end
end R6.SecondVertical
