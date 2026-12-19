import MultiplicativePage
namespace R6.CycleGenerators
open FilteredPage FilteredPassage FilteredDGA PageProduct PageOperator SerrePage
open FilteredMeier FilteredColumns MultiplicativePage
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}
    (M : Model S) (G : Degrees S) (n : ℕ)
abbrev Cy := cycles (page M G n)
abbrev transfer := TotalPassage.linear (columns M G n) (columns M G (n+1))
abbrev Rep (S : Data k C) (n : ℕ) (p : ℤ) := Z S (height n+1) p

def gen (p : ℤ) (x : Rep S n p) : Cy M G n :=
  embed (columns M G n) p (toK S (height n) p x)

theorem value (p : ℤ) (x : Rep S n p) :
    (gen M G n p x).val = atom S (height n) p (FilteredPassage.forget S (height n) p x) := rfl

theorem image (p : ℤ) (x : Rep S n p) :
    transfer M G n (gen M G n p x) = atom S (height n+1) p x := by
  let U := columns M G n
  let V := columns M G (n+1)
  let z := toK S (height n) p x
  change TotalPassage.linear U V (embed U p z) = V.inc p (cl S (height n+1) p x)
  apply TotalPassage.unique V
  intro q
  refine Eq.trans (TotalPassage.formula U V q (embed U p z)) ?_
  by_cases e : q = p
  · subst q
    refine Eq.trans ?_ (V.same p (cl S (height n+1) p x)).symm
    rw [show project U p (embed U p z) = z from Subtype.ext (U.same _ _)]
    exact representative S (height n) p x
  · refine Eq.trans ?_ (V.other q p e (cl S (height n+1) p x)).symm
    rw [show project U q (embed U p z) = 0 from Subtype.ext (U.other q p e _),map_zero]

theorem generate {motive : Cy M G n → Prop} (x : Cy M G n)
    (zero : motive 0) (pure : ∀ p u, motive (gen M G n p u))
    (add : ∀ a b, motive a → motive b → motive (a+b)) : motive x := by
  let U := columns M G n
  obtain ⟨s,hs⟩ := U.finite x.val
  choose z hz using fun p => ontoK S (height n) p (project U p x)
  have eq : ∑ p ∈ s, gen M G n p (z p) = x := by
    apply Subtype.ext
    change (cycles (page M G n)).val (∑ p ∈ s, gen M G n p (z p)) = x.val
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro p _
    change U.inc p (toK S (height n) p (z p)).val = _
    rw [hz]
    rfl
  rw [← eq]
  clear eq hs
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty]
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact add _ _ (pure _ _) ih

theorem genMul (p q : ℤ) (x : Rep S n p) (y : Rep S n q) :
    gen M G n p x * gen M G n q y = gen M G n (p+q) (times M x y) := by
  apply Subtype.ext
  exact multiply M (height n) p q (FilteredPassage.forget S _ _ x) (FilteredPassage.forget S _ _ y)
end
end R6.CycleGenerators
