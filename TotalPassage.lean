import FilteredColumns
namespace R6.TotalPassage
open FilteredPage FilteredPassage SerrePage FilteredColumns
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C] {n : ℕ}
    {S : Data k C} {r : ℤ} {P : Page k n} {Q : Page k (n+1)}
    (U : Columns S r P) (V : Columns S (r+1) Q)

theorem unique (x y : Q.E) (h : ∀ p, V.proj p x = V.proj p y) : x = y := by
  apply sub_eq_zero.mp
  exact detect V _ fun p => by rw [map_sub,h,sub_self]

theorem existsClass (z : cycles P) :
    ∃ y, ∀ p, V.proj p y = passage S r p (project U p z) := by
  obtain ⟨s,hs⟩ := U.finite z.val
  refine ⟨∑ q ∈ s, V.inc q (passage S r q (project U q z)),?_⟩
  intro p
  rw [map_sum]
  by_cases h : p ∈ s
  · rw [Finset.sum_eq_single_of_mem p h (fun q _ hq => V.other p q (Ne.symm hq) _),V.same]
  · have hp : U.proj p z.val = 0 := by
      have t := congrArg (U.proj p) hs
      rw [map_sum] at t
      exact t.symm.trans (Finset.sum_eq_zero fun q hq =>
        U.other p q (fun e => h (e.symm ▸ hq)) _)
    rw [show project U p z = 0 from Subtype.ext hp,map_zero]
    exact Finset.sum_eq_zero fun q hq => V.other p q (fun e => h (e.symm ▸ hq)) _

def image (z : cycles P) := Classical.choose (existsClass U V z)

theorem formula (p : ℤ) (z : cycles P) :
    V.proj p (image U V z) = passage S r p (project U p z) :=
  Classical.choose_spec (existsClass U V z) p

def linear : cycles P →ₗ[k] Q.E where
  toFun := image U V
  map_add' := by
    intro x y
    apply unique V
    intro p
    have e : project U p (x+y) = project U p x + project U p y :=
      Subtype.ext (map_add (U.proj p) x.val y.val)
    rw [map_add,formula,formula,formula,e,map_add]
  map_smul' := by
    intro a x
    apply unique V
    intro p
    have e : project U p (a • x) = a • project U p x :=
      Subtype.ext (map_smul (U.proj p) a x.val)
    rw [RingHom.id_apply,map_smul,formula,formula,e,map_smul]

structure Products : Prop where
  one : linear U V 1 = 1
  mul : ∀ x y, linear U V (x*y) = linear U V x * linear U V y
  vertical : ∀ b y, y ∈ Q.V b ↔ ∃ z : cycles P, z.val ∈ P.V b ∧ linear U V z = y
  parity : ∀ z : cycles P, P.sign z.val = z.val → Q.sign (linear U V z) = linear U V z

def algebra (M : Products U V) : cycles P →ₐ[k] Q.E :=
  AlgHom.ofLinearMap (linear U V) M.one M.mul

def transition (M : Products U V) : Passage P Q :=
  assemble U V (algebra U V M) (formula U V) M.vertical M.parity
end
end R6.TotalPassage
