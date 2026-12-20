import Standard.VertexRing
import Standard.Transport

noncomputable section
namespace Standard
namespace Based
open R6.SerreSpaces Ordinary
open scoped TensorProduct

variable {X Y : TopCat.{0}}
def bi (p : Point X) (q : Point Y) (i n : ℕ) :=
  Submodule.span ℚ {z : Gr p ⊗[ℚ] Gr q | ∃ (b : HV p.x i) (k : ℕ) (_ : i+k=n)
    (a : HV q.x k), z = inG p i b ⊗ₜ[ℚ] inG q k a}

variable (h : Associative) (s : Homology) (f : Fibration) (x : fibre f)
def basePoint (f : Fibration) : Point f.base := ⟨f.b,f.baseConn⟩
def fibrePoint (x : fibre f) (c : PathConnectedSpace (fibre f)) : Point (fibre f) := ⟨x,c⟩

variable (c : PathConnectedSpace (fibre f))
abbrev cart := tens h s (basePoint f) (fibrePoint f x c)

theorem degree (i n : ℕ) :
    (Signed.component h f i n).map (cart h s f x c).toLinearMap =
    bi (basePoint f) (fibrePoint f x c) i n := by
  unfold Signed.component bi
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨b,a,ha,rfl⟩,rfl⟩
    by_cases le : i ≤ n
    · rw [← Nat.cast_sub le,(total h (fibre f)).natG] at ha
      obtain ⟨v,rfl⟩ := ha
      apply Submodule.subset_span
      refine ⟨restrict f.b i b,n-i,by omega,restrict x _ v,?_⟩
      simp only [cart,tens,LinearEquiv.coe_coe,TensorProduct.congr_tmul,onPut]
      rfl
    · rw [Total.G,if_pos (by omega),Submodule.mem_bot] at ha
      rw [ha,TensorProduct.tmul_zero,map_zero]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨b,k,rfl,v,rfl⟩
    obtain ⟨u,rfl⟩ := (bijective f.b s f.baseConn i).2 b
    obtain ⟨w,rfl⟩ := (bijective x s c k).2 v
    apply Submodule.subset_span
    refine ⟨_,⟨u,(total h (fibre f)).inc k w,?_,rfl⟩,?_⟩
    · rw [Nat.cast_add,add_sub_cancel_left,(total h (fibre f)).natG]
      exact ⟨w,rfl⟩
    · simp only [cart,tens,LinearEquiv.coe_coe,TensorProduct.congr_tmul,onPut]
      rfl

abbrev TT (p : Point X) (q : Point Y) := Gr p ⊗[ℚ] Gr q

def bilinear (p : Point X) (q : Point Y) : TT p q →ₗ[ℚ] TT p q →ₗ[ℚ] TT p q :=
  LinearMap.mk₂ ℚ (plain h s p q)
    (by intros; simp only [plain,map_add,add_mul])
    (by intros; simp only [plain,map_smul,smul_mul_assoc])
    (by intros; simp only [plain,map_add,mul_add])
    (by intros; simp only [plain,map_smul,mul_smul_comm])

def tensorCup (p : Point X) (q : Point Y) (M : TT p q →ₗ[ℚ] TT p q →ₗ[ℚ] TT p q) : Prop :=
  ∀ {i j m n} (a : ZV p.x i) (b : ZV q.x j) (u : ZV p.x m) (v : ZV q.x n),
    M (elem p a ⊗ₜ[ℚ] elem q b) (elem p u ⊗ₜ[ℚ] elem q v) =
      elem p (pairV s p a u) ⊗ₜ[ℚ] elem q (pairV s q b v)

/-- Serre II §10(b) Prop. 8, with the sign of II §8 Thm. 3.
The two degrees here are base and total degree. The isomorphism
is stated on cohomology with fixed vertices, in the tensor-to-page direction. -/
structure TensorDescription where
  iso : (Gr (basePoint f) ⊗[ℚ] Gr (fibrePoint f x c)) ≃ₗ[ℚ] Vertex.sumV f.p x.val 2
  bigraded : ∀ i n, (bi (basePoint f) (fibrePoint f x c) i n).map iso.toLinearMap =
    LinearMap.range (Vertex.put f.p x.val 2 i n)
  cup : ∀ M, tensorCup s (basePoint f) (fibrePoint f x c) M → ∀ i j m n a b,
    iso ((-1:ℚ)^((m-i)*j) • M
      (iso.symm (Vertex.put f.p x.val 2 i m a)) (iso.symm (Vertex.put f.p x.val 2 j n b))) =
      Vertex.put f.p x.val 2 (i+j) (m+n) (Vertex.product f.p x.val 2 i j m n a b)

def prop8 (s : Homology) : Prop :=
  ∀ (g : Fibration) (y : fibre g) (p : PathConnectedSpace (fibre g)),
    SerreLifting.ConditionR g.p → ConstantSystems g.base →
    (∀ j, Module.Finite ℚ (HV y j)) → Nonempty (TensorDescription s g y p)

def convert (t : TensorDescription s f x c) : Vertex.Second h f x where
  e := ((cart h s f x c).trans t.iso).symm
  graded := by
    intro i n
    let E := (cart h s f x c).trans t.iso
    change LinearMap.range (E.symm.toLinearMap.comp _) = _
    have e : (Signed.component h f i n).map E.toLinearMap =
        LinearMap.range (Vertex.put f.p x.val 2 i n) := by
      rw [← t.bigraded,← degree h s f x c,← Submodule.map_comp]
      rfl
    rw [LinearMap.range_comp,← e,← Submodule.map_comp]
    have unit : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id :=
      LinearMap.ext fun a => E.symm_apply_apply a
    rw [unit,Submodule.map_id]
  prod := by
    intro i j m n a b
    have ok : tensorCup s (basePoint f) (fibrePoint f x c)
        (bilinear h s (basePoint f) (fibrePoint f x c)) :=
      fun a b u v => plain_pure h s _ _ a b u v
    rw [← t.cup _ ok]
    simp only [LinearEquiv.trans_symm,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
      map_smul,bilinear,LinearMap.mk₂_apply,plain,cart]

theorem toSerre (law : prop8 s) : Serre1951 h := by
  intro g y hg hb hf fin
  let p : PathConnectedSpace (fibre g) := inferInstance
  have fd (j) : Module.Finite ℚ (HV y j) := by
    letI := fin.1 j
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective y s p j))
  obtain ⟨t⟩ := law g y p hg (trivialize g.base hb) fd
  exact ⟨convert h s g y p t⟩
end Based
end Standard
