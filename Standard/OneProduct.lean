import Standard.ProductUniqueness

noncomputable section
namespace Standard.Based
open R6.SerreSpaces Singular.Theta
open scoped TensorProduct
variable (cmp : Isomorphism chain) (s : Homology) (f : Fibration) (x : fibre f)
variable (c : PathConnectedSpace (fibre f))

/-- Serre II §10(b), Proposition 8, using a single fixed multiplication.
The sign is the one in II §8, Theorem 3. -/
structure SingleProduct where
  iso : (Gr (basePoint f) ⊗[ℚ] Gr (fibrePoint f x c)) ≃ₗ[ℚ] Vertex.sumV f.p x.val 2
  bigraded : ∀ i n, (bi (basePoint f) (fibrePoint f x c) i n).map iso.toLinearMap =
    LinearMap.range (Vertex.put f.p x.val 2 i n)
  cup : ∀ i j m n a b,
    iso ((-1:ℚ)^((m-i)*j) • bilinear (Singular.classAssoc cmp) s (basePoint f) (fibrePoint f x c)
      (iso.symm (Vertex.put f.p x.val 2 i m a)) (iso.symm (Vertex.put f.p x.val 2 j n b))) =
      Vertex.put f.p x.val 2 (i+j) (m+n) (Vertex.product f.p x.val 2 i j m n a b)

def serreProduct (cmp : Isomorphism chain) (s : Homology) : Prop :=
  ∀ (g : Fibration) (y : fibre g) (p : PathConnectedSpace (fibre g)),
    SerreLifting.ConditionR g.p → ConstantSystems g.base →
    (∀ j, Module.Finite ℚ (HV y j)) → Nonempty (SingleProduct cmp s g y p)

theorem productIff : serreProduct cmp s ↔ prop8 s := by
  constructor
  · intro law g y p hg ht hf
    obtain ⟨t⟩ := law g y p hg ht hf
    refine ⟨⟨t.iso,t.bigraded,?_⟩⟩
    exact (ProductUniqueness.testOne (basePoint g) (fibrePoint g y p) cmp s
      (fun M => ∀ i j m n a b,
        t.iso ((-1:ℚ)^((m-i)*j) • M
          (t.iso.symm (Vertex.put g.p y.val 2 i m a)) (t.iso.symm (Vertex.put g.p y.val 2 j n b))) =
        Vertex.put g.p y.val 2 (i+j) (m+n) (Vertex.product g.p y.val 2 i j m n a b))).mpr t.cup
  · intro law g y p hg ht hf
    obtain ⟨t⟩ := law g y p hg ht hf
    refine ⟨⟨t.iso,t.bigraded,t.cup _ ?_⟩⟩
    exact fun a b u v => plain_pure (Singular.classAssoc cmp) s _ _ a b u v
end Standard.Based
