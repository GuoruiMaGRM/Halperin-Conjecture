import Statements
namespace R6.SerrePage
noncomputable section
variable (k : Type) [Field k]

/-- The vertical grading and total parity data used from a multiplicative page.
The index n denotes page r = n + 2. -/
structure Page (n : ℕ) where
  E : Type
  [ring : Ring E]
  [alg : Algebra k E]
  V : ℤ → Submodule k E
  d : E →ₗ[k] E
  sign : E → E
  sign_one : sign 1 = 1
  square : ∀ x, d (d x) = 0
  rule : ∀ x y, d (x*y) = d x*y + sign x*d y
  shift : ∀ b x, x ∈ V b → d x ∈ V (b - (n+1 : ℤ))

attribute [instance] Page.ring Page.alg
variable {k} {n : ℕ} (P : Page k n) (Q : Page k (n+1))

theorem unit : P.d 1 = 0 := by
  have h := P.rule 1 1
  rw [one_mul,mul_one,P.sign_one,one_mul] at h
  exact (add_eq_left).mp h.symm

def cycles : Subalgebra k P.E where
  carrier := {x | P.d x = 0}
  zero_mem' := map_zero _
  one_mem' := unit P
  add_mem' := by
    intro x y hx hy
    change P.d x = 0 at hx
    change P.d y = 0 at hy
    change P.d (x+y) = 0
    rw [map_add,hx,hy,add_zero]
  mul_mem' := by
    intro x y hx hy
    change P.d x = 0 at hx
    change P.d y = 0 at hy
    change P.d (x*y) = 0
    rw [P.rule,hx,hy,zero_mul,mul_zero,add_zero]
  algebraMap_mem' := by
    intro c
    change P.d (algebraMap k P.E c) = 0
    rw [Algebra.algebraMap_eq_smul_one,map_smul,unit,smul_zero]

/-- Multiplicative cycle-class map onto the next page, with boundaries as kernel. -/
structure Passage where
  cls : cycles P →ₐ[k] Q.E
  onto : Function.Surjective cls
  kernel : ∀ z, cls z = 0 ↔ ∃ x, P.d x = z.val
  graded : ∀ b y, y ∈ Q.V b ↔ ∃ z : cycles P, z.val ∈ P.V b ∧ cls z = y
  parity : ∀ z : cycles P, P.sign z.val = z.val → Q.sign (cls z) = cls z

variable {P Q} (T : Passage P Q)
def allCycles (h : P.d = 0) : P.E →ₐ[k] cycles P :=
  (AlgHom.id k P.E).codRestrict (cycles P) fun x => by
    change P.d x = 0
    rw [h]
    rfl

def nextMap (T : Passage P Q) (h : P.d = 0) := T.cls.comp (allCycles h)

theorem bijective (T : Passage P Q) (h : P.d = 0) : Function.Bijective (nextMap T h) := by
  constructor
  · intro x y eq
    have z : T.cls (allCycles h (x-y)) = 0 := by
      change nextMap T h (x-y) = 0
      rw [map_sub,eq,sub_self]
    obtain ⟨t,ht⟩ := (T.kernel _).mp z
    rw [h] at ht
    exact sub_eq_zero.mp ht.symm
  · intro y
    obtain ⟨z,rfl⟩ := T.onto y
    exact ⟨z.val,rfl⟩

def nextEquiv (T : Passage P Q) (h : P.d = 0) : P.E ≃ₐ[k] Q.E :=
  AlgEquiv.ofBijective (nextMap T h) (bijective T h)

theorem grading (T : Passage P Q) (h : P.d = 0) (b : ℤ) (x : P.E) :
    nextEquiv T h x ∈ Q.V b ↔ x ∈ P.V b := by
  rw [T.graded]
  constructor
  · rintro ⟨z,hz,e⟩
    have eq : z.val = x := (nextEquiv T h).injective e
    exact eq ▸ hz
  · intro hx
    exact ⟨allCycles h x,hx,rfl⟩
end
end R6.SerrePage
