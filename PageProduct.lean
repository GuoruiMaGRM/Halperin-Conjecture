import FilteredDGA
namespace R6.PageProduct
open FilteredPage FilteredDGA
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (r p q : ℤ)

def raw : Z S r p →ₗ[k] Z S r q →ₗ[k] E S r (p+q) :=
  LinearMap.mk₂ k (fun x y => cl S r _ (times M x y))
    (fun x y z => by rw [← map_add]; exact congrArg _ (Subtype.ext (add_mul x.val y.val z.val)))
    (fun a x y => by rw [← map_smul]; exact congrArg _ (Subtype.ext (smul_mul_assoc a x.val y.val)))
    (fun x y z => by rw [← map_add]; exact congrArg _ (Subtype.ext (mul_add x.val y.val z.val)))
    (fun a x y => by rw [← map_smul]; exact congrArg _ (Subtype.ext (mul_smul_comm a x.val y.val)))

def first : E S r p →ₗ[k] Z S r q →ₗ[k] E S r (p+q) :=
  (rel S r p).liftQ (raw M r p q) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    exact FilteredDGA.left M x y ((Submodule.Quotient.mk_eq_zero _).mpr hx))

def prod : E S r p →ₗ[k] E S r q →ₗ[k] E S r (p+q) :=
  ((rel S r q).liftQ (first M r p q).flip (by
    intro y hy
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro a
    obtain ⟨x,rfl⟩ := onto S r p a
    exact FilteredDGA.right M x y ((Submodule.Quotient.mk_eq_zero _).mpr hy))).flip

theorem compute (x : Z S r p) (y : Z S r q) :
    prod M r p q (cl S r p x) (cl S r q y) = cl S r _ (times M x y) := rfl

abbrev Total (S : Data k C) (r : ℤ) := DirectSum ℤ (E S r)
abbrev inc (S : Data k C) (r p : ℤ) := DirectSum.lof k ℤ (E S r) p
abbrev proj (S : Data k C) (r p : ℤ) := DirectSum.component k ℤ (E S r) p
def atom (S : Data k C) (r p : ℤ) := (inc S r p).comp (cl S r p)

theorem induction (S : Data k C) (r : ℤ) (P : Total S r → Prop)
    (h0 : P 0) (ha : ∀ p x, P (atom S r p x))
    (hs : ∀ x y, P x → P y → P (x+y)) (x : Total S r) : P x := by
  refine DirectSum.induction_on x h0 ?_ hs
  intro i z
  obtain ⟨u,rfl⟩ := onto S r i z
  exact ha i u

theorem eqAtom {S : Data k C} {r p q : ℤ} {x : Z S r p} {y : Z S r q}
    (h : p = q) (e : x.val = y.val) : atom S r p x = atom S r q y := by
  subst q
  exact congrArg _ (Subtype.ext e)

def entry : E S r p →ₗ[k] E S r q →ₗ[k] Total S r :=
  LinearMap.mk₂ k (fun a b => inc S r (p+q) (prod M r p q a b))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def mul : Total S r →ₗ[k] Total S r →ₗ[k] Total S r :=
  DirectSum.toModule k ℤ _ fun i =>
    (DirectSum.toModule k ℤ _ fun j => (entry M r i j).flip).flip

theorem multiply (x : Z S r p) (y : Z S r q) :
    mul M r (atom S r p x) (atom S r q y) = atom S r (p+q) (times M x y) := by
  unfold mul atom inc
  rw [LinearMap.comp_apply,LinearMap.comp_apply,DirectSum.toModule_lof,
    LinearMap.flip_apply,DirectSum.toModule_lof]
  rfl
end
end R6.PageProduct
