import Standard.SerreBridge
import Standard.Associativity
import Standard.Presentation
open Standard Standard.Based
open scoped TensorProduct
namespace Standard.ProductUniqueness
variable {X Y : TopCat.{0}} (p : Point X) (q : Point Y)
theorem generators {P : Gr p → Prop} (z : Gr p) (zero : P 0)
    (pure : ∀ m (a : ZV p.x m), P (elem p a))
    (add : ∀ a b, P a → P b → P (a+b)) : P z := by
  refine DirectSum.induction_on z zero ?_ add
  intro m u
  obtain ⟨a,rfl⟩ := (RV p.x m).mkQ_surjective u
  exact pure m a

theorem tensorGenerators {P : TT p q → Prop} (z : TT p q) (zero : P 0)
    (pure : ∀ i j (a : ZV p.x i) (b : ZV q.x j), P (elem p a ⊗ₜ[ℚ] elem q b))
    (add : ∀ a b, P a → P b → P (a+b)) : P z := by
  refine TensorProduct.induction_on z zero ?_ add
  intro u v
  induction u using generators p with
  | zero => simpa using zero
  | add a b ha hb => rw [TensorProduct.add_tmul];exact add _ _ ha hb
  | pure i a =>
    induction v using generators q with
    | zero => simpa using zero
    | add a b ha hb => rw [TensorProduct.tmul_add];exact add _ _ ha hb
    | pure j b => exact pure i j a b

theorem uniqueCup (s : Based.Homology) (M N : TT p q →ₗ[ℚ] TT p q →ₗ[ℚ] TT p q)
    (hm : tensorCup s p q M) (hn : tensorCup s p q N) : M = N := by
  apply LinearMap.ext
  intro u
  induction u using tensorGenerators p q with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | pure i j a b =>
    apply LinearMap.ext
    intro v
    induction v using tensorGenerators p q with
    | zero => simp
    | add c d hc hd => rw [map_add,map_add,hc,hd]
    | pure k l c d => exact (hm a b c d).trans (hn a b c d).symm

/-- In TensorDescription.cup the universal quantifier is equivalent to testing
the single product constructed from the other hypotheses. -/
theorem testOne (iso : Singular.Theta.Isomorphism Singular.Theta.chain) (s : Based.Homology)
    (P : (TT p q →ₗ[ℚ] TT p q →ₗ[ℚ] TT p q) → Prop) :
    (∀ M, tensorCup s p q M → P M) ↔ P (bilinear (Singular.classAssoc iso) s p q) := by
  have ok : tensorCup s p q (bilinear (Singular.classAssoc iso) s p q) :=
    fun a b u v => plain_pure _ s p q a b u v
  constructor
  · exact fun h => h _ ok
  · intro h M hm
    rw [uniqueCup p q s _ _ hm ok]
    exact h

open Standard.Singular
theorem singularGenerators {P : AllS X → Prop} (z : AllS X) (zero : P 0)
    (pure : ∀ m (a : Z X m), P (putZ a))
    (add : ∀ a b, P a → P b → P (a+b)) : P z := by
  refine DirectSum.induction_on z zero ?_ add
  intro m u
  obtain ⟨a,rfl⟩ := (R X m).mkQ_surjective u
  exact pure m a

/-- The representative formula determines the product on the whole direct sum. -/
theorem uniqueSingular (iso : Theta.Isomorphism Theta.chain)
    (M : AllS X →ₗ[ℚ] AllS X →ₗ[ℚ] AllS X)
    (hm : ∀ {m n} (a : Z X m) (b : Z X n), M (putZ a) (putZ b) = putZ (AW.pair a b))
    (x y : AllS X) : M x y = times (classAssoc iso) iso X x y := by
  induction x using singularGenerators with
  | zero => simp [times]
  | add a b ha hb => rw [map_add,LinearMap.add_apply,ha,hb];simp only [times,map_add,add_mul]
  | pure m a =>
    induction y using singularGenerators with
    | zero => simp [times]
    | add b c hb hc => rw [map_add,hb,hc];simp only [times,map_add,mul_add]
    | pure n b => exact (hm a b).trans (formula _ iso a b)
end Standard.ProductUniqueness
