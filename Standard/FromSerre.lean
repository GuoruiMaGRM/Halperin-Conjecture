import Standard.Assemble
import Standard.DetectLoops
import Standard.OneProduct

noncomputable section
namespace Standard.SerreEight
open R6.SerreSpaces Based Singular.Theta
open scoped TensorProduct
variable {f : Fibration} {x : fibre f} {T : Systems f x} (h : SimplyConnectedSpace f.base)
  (A : PropositionSix f x T) (fin : ∀ q, Module.Finite ℚ (HV x q)) (p : PathConnectedSpace (fibre f))
  (cmp : Isomorphism chain) (s : Homology)

set_option maxHeartbeats 600000
include h A fin p cmp s in
theorem multiplicative (law : TheoremThree f x T A) (i j m n : ℕ) (a : Page f x i m)
    (d : Page f x j n) :
    assemble h A fin p ((-1:ℚ)^((m-i)*j) •
      bilinear (Singular.classAssoc cmp) s (basePoint f) (fibrePoint f x p)
        ((assemble h A fin p).symm (Vertex.put f.p x.val 2 i m a))
        ((assemble h A fin p).symm (Vertex.put f.p x.val 2 j n d))) =
    Vertex.put f.p x.val 2 (i+j) (m+n) (Vertex.product f.p x.val 2 i j m n a d) := by
  induction a using generate h A fin i m with
  | zero => simp [Vertex.product]
  | add a b ha hb =>
    simp only [Vertex.product,map_add,LinearMap.add_apply,smul_add] at ha hb ⊢
    rw [ha,hb]
  | simple q e a v =>
    subst m
    induction d using generate h A fin j n with
    | zero => simp [Vertex.product]
    | add a b ha hb =>
      simp only [Vertex.product,map_add,LinearMap.add_apply,smul_add] at ha hb ⊢
      rw [ha,hb]
    | simple t e d w =>
      subst n
      have u := simple h A fin law s p a v d w
      simp only [Nat.add_sub_cancel_left,← pure h A fin p,LinearEquiv.symm_apply_apply] at u ⊢
      rw [u,map_smul]
      apply congrArg
      apply congrArg
      exact plain_pure (Singular.classAssoc cmp) s (basePoint f) (fibrePoint f x p) a v d w

theorem propositionEight (law : source) (cmp : Isomorphism chain) (s : Homology) :
    serreProduct cmp s := by
  intro g y c hg ht hf
  have hb := detects ht g.baseConn
  obtain ⟨T,A,P⟩ := law g y c hg hb
  exact ⟨⟨assemble hb A hf c,graded hb A hf c,multiplicative hb A hf c cmp s P⟩⟩
end Standard.SerreEight
