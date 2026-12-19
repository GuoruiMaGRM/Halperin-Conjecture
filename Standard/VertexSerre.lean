import Standard.VertexQuotient
noncomputable section
namespace Standard
namespace Vertex
open R6.SerreSpaces Ordinary Filtration
open scoped TensorProduct
variable {X B : TopCat.{0}} (p : C(X,B)) (x : X) (r : ℕ)

abbrev sumV := DirectSum (ℕ × ℕ) (fun d => page p x r d.1 d.2)
def put (i n : ℕ) : page p x r i n →ₗ[ℚ] sumV p x r :=
  DirectSum.lof ℚ (ℕ × ℕ) (fun d => page p x r d.1 d.2) (i,n)

def allIso : sumPage p x r ≃ₗ[ℚ] sumV p x r := by
  let L : sumPage p x r →ₗ[ℚ] sumV p x r :=
    DirectSum.lmap (fun d : ℕ × ℕ => restrictE p x r d.1 d.2)
  exact LinearEquiv.ofBijective L ⟨(DirectSum.lmap_injective _).mpr
    (fun d => faithful p x r d.1 d.2),(DirectSum.lmap_surjective _).mpr
    (fun d => onto p x r d.1 d.2)⟩

theorem allPut (i n : ℕ) (a : E p x r i n) :
    allIso p x r (inc p x r i n a) = put p x r i n (iso p x r i n a) := by
  unfold allIso inc put
  simp only [LinearEquiv.ofBijective_apply,DirectSum.lmap_lof]
  rfl

def product (i j m n : ℕ) (a : page p x r i m) (b : page p x r j n) :=
  iso p x r (i+j) (m+n) (Filtration.mul p x r i j m n
    ((iso p x r i m).symm a) ((iso p x r j n).symm b))

theorem compute (i j m n : ℕ) (a : Z p x r i m) (b : Z p x r j n) :
    product p x r i j m n ((relV p x r i m).mkQ (restrictZ p x r i m a))
      ((relV p x r j n).mkQ (restrictZ p x r j n b)) =
    (relV p x r (i+j) (m+n)).mkQ (restrictZ p x r (i+j) (m+n) (times a b)) := by
  change product p x r i j m n (iso p x r i m (q p x _ _ _ a))
    (iso p x r j n (q p x _ _ _ b)) = _
  rw [product,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

variable (h : Associative) (f : Fibration) (y : fibre f)

structure Second where
  e : sumV f.p y.val 2 ≃ₗ[ℚ] ((total h f.base).A ⊗[ℚ] (total h (fibre f)).A)
  graded : ∀ i n, LinearMap.range (e.toLinearMap.comp (put f.p y.val 2 i n)) =
    Signed.component h f i n
  prod : ∀ i j m n a b,
    e (put f.p y.val 2 (i+j) (m+n) (product f.p y.val 2 i j m n a b)) =
      (-1:ℚ)^((m-i)*j) • (e (put f.p y.val 2 i m a) * e (put f.p y.val 2 j n b))

def Serre (h : Associative) : Prop :=
  ∀ (f : Fibration) (x : fibre f), SimplyConnectedSpace f.base →
    SimplyConnectedSpace (fibre f) → finiteFamily (H (fibre f)) → Nonempty (Second h f x)

def convertSecond (C : Second h f y) : Signed.Comparison h f y where
  e := (allIso f.p y.val 2).trans C.e
  graded := by
    intro i n
    rw [← C.graded]
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨iso f.p y.val 2 i n a,?_⟩
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,allPut]
    · rintro ⟨a,rfl⟩
      refine ⟨(iso f.p y.val 2 i n).symm a,?_⟩
      simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,allPut,
        LinearEquiv.apply_symm_apply]
  product := by
    intro i j m n a b
    simp only [LinearEquiv.trans_apply,allPut]
    simpa only [product,LinearEquiv.symm_apply_apply] using
      C.prod i j m n (iso f.p y.val 2 i m a) (iso f.p y.val 2 j n b)

theorem transport (s : Serre h) : Signed.Serre h := by
  intro g z hb hf fin
  obtain ⟨C⟩ := s g z hb hf fin
  exact ⟨convertSecond h g z C⟩

end Vertex

theorem halperin26 (h : Ordinary.Associative) (cw : CWApprox) (wi : WeakCohomology)
    (nn : Nonnegative) (pos : PositiveQuotient h) (ss : Vertex.Serre h) : Conjecture :=
  concreteHalperin h cw wi nn pos (Vertex.transport h ss)
end Standard
