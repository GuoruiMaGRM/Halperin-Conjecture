import Standard.SecondOnly
noncomputable section
namespace Standard
open R6 R6.SerreSpaces R6.RationalProfile R6.TensorSlice Filtration TensorProduct

variable {X Y : TopCat.{0}} {p : C(X,Y)} {x : X} {n : ℕ}

def column (p : C(X,Y)) (x : X) (w : cycles X n) : Z p x 2 0 n := by
  refine ⟨w.val,?_,?_⟩
  · intro u _ h
    rcases h with h|⟨k,hk,_⟩
    · exact w.property.1 u h
    · omega
  · change delta X n w.val ∈ F p x _ _
    rw [LinearMap.mem_ker.mp w.property.2]
    exact Submodule.zero_mem _

/-- Surjectivity of ordinary cohomology onto cohomology computed on
cubes all of whose vertices are x. A primitive is extended off these cubes. -/
def BasedComparison : Prop :=
  ∀ (X : TopCat.{0}) (_ : PathConnectedSpace X) (x : X) (n : ℕ) (z : Raw X n),
    (∀ u, based x u → degenerate u → z u = 0) →
    (∀ u, based x u → delta X n z u = 0) →
    ∃ w : cycles X n, ∃ v ∈ boundaries X n, ∀ u, based x u → z u - w.val u = v u

theorem ordinaryBoundary {v : Raw X n} (hv : v ∈ boundaries X n) :
    v ∈ imageD p x (-1) n := by
  cases n with
  | zero => exact hv
  | succ n =>
    obtain ⟨u,hu,rfl⟩ := hv
    refine ⟨u,?_,rfl⟩
    intro t _ h
    rcases h with h|⟨k,hk,_⟩
    · exact hu t h
    · omega

theorem columnOnto (bc : BasedComparison) (pc : PathConnectedSpace X) (h : Collapse p x)
    (a : E p x 2 0 n) : ∃ w : cycles X n, q p x 2 0 n (column p x w) = a := by
  obtain ⟨z,rfl⟩ := (relations p x 2 0 n).mkQ_surjective a
  obtain ⟨y,hy,d,dy⟩ := liftCriterion.mp h 0 n z
  obtain ⟨w,v,hv,e⟩ := bc X pc x n y (fun u hu hd => hy u hu (.inl hd)) dy
  refine ⟨w,?_⟩
  change q p x _ _ _ _ = q p x _ _ _ z
  rw [eq_comm,← sub_eq_zero,← map_sub]
  apply (exactClass p x _).mpr
  change z.val - w.val ∈ N p x 2 0 n
  unfold N
  refine Submodule.mem_sup.mpr ⟨z.val-w.val-v,?_,v,?_,sub_add_cancel _ _⟩
  · intro u hu hd
    change z.val u - w.val u - v u = 0
    have f : z.val u - y u = 0 := d u hu hd
    rw [sub_eq_zero.mp f,e u hu,sub_self]
  · simpa using (ordinaryBoundary (p := p) (x := x) hv)

def aug (B : Total Y) (b : Y) : B.A →ₗ[ℚ] ℚ :=
  pointIso.symm.toLinearMap.comp ((induced (ContinuousMap.const pt b) 0).comp (B.pr 0))

theorem augOne (B : Total Y) (b : Y) : aug B b 1 = 1 := by
  rw [← B.unit]
  unfold aug
  rw [LinearMap.comp_apply,LinearMap.comp_apply,B.left]
  exact pointIso.symm_apply_apply 1

theorem tensorCancel {A : Type} [CommRing A] [Algebra ℚ A] (B : Total Y) (b : Y)
    {u v : A} (e : (1:B.A) ⊗ₜ[ℚ] u = (1:B.A) ⊗ₜ[ℚ] v) : u = v := by
  have t := congrArg (slice (aug B b)) e
  simpa only [TensorSlice.pure,augOne,one_smul] using t

/-- Compatibility of the second-page comparison on ordinary cocycles only. -/
def SerreE2Restriction : Prop :=
  ∀ (f : Fibration) (x : fibre f), SimplyConnectedSpace f.base →
    SimplyConnectedSpace (fibre f) → finiteFamily (H (fibre f)) →
    ∀ (A : Total (fibre f)) (a : fibre f) (P : FPres A a),
    ∃ (B : Total f.base) (C : E2Data f x B A a P),
      letI : CommRing A.A := commRing P
      ∀ n (w : cycles f.total n),
        C.frame.put 0 n (q f.p x.val 2 0 n (column f.p x.val w)) =
          (1:B.A) ⊗ₜ[ℚ] A.inc n (cls (restrictCycle (inclusion f) w))

theorem forgetRestriction (s : SerreE2Restriction) : SerreE2 := by
  intro f x hb hf fin A a P
  obtain ⟨B,C,_⟩ := s f x hb hf fin A a P
  exact ⟨B,⟨C⟩⟩

theorem fibreE2 (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2Restriction) (bc : BasedComparison)
    (f : Fibration) (x : fibre f) (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0) (n : ℕ) :
    Function.Surjective (induced (inclusion f) n) := by
  obtain ⟨A,a,⟨P⟩⟩ := obtainPresentation cw wi nn pos kf el ne
  obtain ⟨B,C,edge⟩ := ss f x hb el.1 el.2.1 A a P
  letI : CommRing A.A := commRing P
  intro z
  have hz : A.inc n z ∈ A.G n := by rw [A.natG]; exact ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := C.rows.unitTensor n _ hz
  obtain ⟨w,hw⟩ := columnOnto bc f.totalConn (fromSecond C el.2.1) v
  refine ⟨cls w,?_⟩
  apply A.inj n
  apply tensorCancel B f.b
  rw [induced_cls,← edge n w,hw,hv]
end Standard
