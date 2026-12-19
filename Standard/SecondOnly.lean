import Standard.TensorPage
import Standard.Pullback
import Standard.Lifting
noncomputable section
namespace Standard
open R6 R6.SerreSpaces R6.RationalProfile R6.TensorSlice Filtration TensorProduct

namespace Second
variable {X Y W : TopCat.{0}} {p : C(X,Y)} {x : X} {A : Type} [CommRing A] [Algebra ℚ A]
  {B : Total W} {G : ℤ → Submodule ℚ A}

def block (B : Total W) (G : ℤ → Submodule ℚ A) (i n : ℕ) :=
  Submodule.span ℚ {z : B.A ⊗[ℚ] A | ∃ b : H W i, ∃ a ∈ G ((n:ℤ)-i), z = B.inc i b ⊗ₜ[ℚ] a}

/-- Bigraded multiplicative comparison on the specified second page only.
The tensor sign is trivial for an even fibre. -/
structure Comparison (p : C(X,Y)) (x : X) (B : Total W) (G : ℤ → Submodule ℚ A) where
  e : sumPage p x 2 ≃ₗ[ℚ] B.A ⊗[ℚ] A
  graded : ∀ i n, LinearMap.range (e.toLinearMap.comp (inc p x 2 i n)) = block B G i n
  product : ∀ i j m n a b,
    e (inc p x 2 (i+j) (m+n) (Filtration.mul p x 2 i j m n a b)) =
      e (inc p x 2 i m a) * e (inc p x 2 j n b)

namespace Comparison
variable (C : Comparison p x B G)

def frame : Frame p x 2 (B.A ⊗[ℚ] A) := Frame.fromSum C.e C.product

theorem range (i n : ℕ) : LinearMap.range (C.frame.put i n) = block B G i n := C.graded i n

theorem rows : Rows B G C.frame where
  vertical := by
    intro i n a
    have sub : LinearMap.range (C.frame.put i n) ≤ layer B.A (G ((n:ℤ)-i)) := by
      rw [C.range]
      apply Submodule.span_le.mpr
      rintro _ ⟨b,z,hz,rfl⟩
      exact member _ hz
    exact sub ⟨a,rfl⟩
  pure := by
    intro i n b a ha
    change B.inc i b ⊗ₜ[ℚ] a ∈ LinearMap.range (C.frame.put i (i+n))
    rw [C.range]
    exact Submodule.subset_span ⟨b,a,by rwa [show (↑(i+n:ℕ):ℤ)-i = n by omega],rfl⟩
end Comparison
end Second

variable {f : Fibration} {x : fibre f}
abbrev E2Data (f : Fibration) (x : fibre f) (B : Total f.base)
    (A : Total (fibre f)) (a : fibre f) (P : FPres A a) :=
  letI : CommRing A.A := commRing P
  Second.Comparison f.p x.val B A.G

def SerreE2 : Prop :=
  ∀ (f : Fibration) (x : fibre f), SimplyConnectedSpace f.base →
    SimplyConnectedSpace (fibre f) → finiteFamily (H (fibre f)) →
    ∀ (A : Total (fibre f)) (a : fibre f) (P : FPres A a),
    ∃ B : Total f.base, Nonempty (E2Data f x B A a P)

theorem fromSecond {B : Total f.base} {A : Total (fibre f)} {a : fibre f}
    {P : FPres A a} (C : E2Data f x B A a P) (fin : finiteFamily (H (fibre f))) :
    Collapse f.p x.val := by
  letI : CommRing A.A := commRing P
  letI : Module.Finite ℚ A.A := A.finite fin
  letI : Module.Finite ℚ (profile A a).H := A.finite fin
  exact C.rows.collapse (EvenFibre.one P.e P.graded) (EvenFibre.negative P.e P.graded)
    (EvenFibre.rigid P.e P.graded P.hom P.wp P.pos
      (Module.Finite.of_surjective P.e.symm.toLinearEquiv.toLinearMap P.e.symm.surjective))
    (EvenFibre.evenInduction P.e P.graded P.ev)

theorem collapseE2 (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2) (f : Fibration) (x : fibre f)
    (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0) : Collapse f.p x.val := by
  obtain ⟨A,a,⟨P⟩⟩ := obtainPresentation cw wi nn pos kf el ne
  obtain ⟨B,⟨C⟩⟩ := ss f x hb el.1 el.2.1 A a P
  exact fromSecond C el.2.1

theorem halperinE2 (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2) : Conjecture := by
  intro f x _ _ kf _ hb el ne
  exact collapseE2 cw wi nn pos ss f x kf hb el ne

theorem differentialsE2 (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (ss : SerreE2) (f : Fibration) (x : fibre f)
    (kf : kSpace (fibre f)) (hb : SimplyConnectedSpace f.base)
    (el : elliptic (fibre f)) (ne : euler (fibre f) ≠ 0) :
    ∀ r i n (hr : 2 ≤ r), d (canonical f.p x.val) r i n hr = 0 :=
  (criterion (canonical f.p x.val)).mp (collapseE2 cw wi nn pos ss f x kf hb el ne)
end Standard
