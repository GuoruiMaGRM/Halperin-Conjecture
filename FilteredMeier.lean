import TotalPassage
import EdgeQuotient
namespace R6.FilteredMeier
open FilteredPage FilteredPassage FilteredColumns TotalPassage SerrePage CanonicalEdge HilbertPiece
noncomputable section
variable {k C A B σ : Type} [Field k] [AddCommGroup C] [Module k C]
    {S : Data k C} {P : (n : ℕ) → Page k n}

def height : ℕ → ℤ
  | 0 => 2
  | n+1 => height n + 1

theorem index (n : ℕ) : height n = (n:ℤ)+2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [height,ih]; omega

variable (U : ∀ n, Columns S (height n) (P n))
    (M : ∀ n, Products (U n) (U (n+1)))

def maps (n : ℕ) : Passage (P n) (P (n+1)) := transition (U n) (U (n+1)) (M n)

def filtration (S : Data k C) (n : ℕ) := S.F (height n)

def read (S : Data k C) (r : ℤ) :
    E S r r →ₗ[k] (C ⧸ (S.F (r+1) ⊔ (S.F 1).map S.D)) :=
  (rel S r r).liftQ (((S.F (r+1) ⊔ (S.F 1).map S.D).mkQ).comp (Z S r r).subtype)
    (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      change x.val ∈ S.F (r+1) ⊔ (S.F (r-r+1)).map S.D at hx
      rwa [sub_self,zero_add] at hx)

def comparison : FilteredEdge.Comparison P S.D (S.F 1) (filtration S) where
  readout n := (read S (height n)).comp ((U n).proj (height n))
  computes := by
    intro n x hx
    let r := height n
    let z : Z S r 0 := ⟨x,full S x,by rw [zero_add]; exact hx⟩
    refine ⟨(U n).inc 0 (cl S r 0 z),?_⟩
    change read S r ((U n).proj r ((P n).d ((U n).inc 0 (cl S r 0 z)))) = _
    rw [(U n).component 0 r (zero_add r).symm,(U n).same]
    rfl

include U in
theorem noOut (zero : ∀ n, (P n).d = 0) : NoOut S := by
  intro n
  rw [← index]
  exact columnZero (U n) (zero n) 0

variable [CommRing A] [Algebra k A] [Ring B] [Algebra k B]
    {w d : σ → ℕ} {f : σ → MvPolynomial σ k} {G : ℤ → Submodule k A}
    (chart : Meier.Second B G (P 0))
    (e : (MvPolynomial σ k ⧸ Ideal.span (Set.range f)) ≃ₐ[k] A)
    (gr : ∀ b x, e x ∈ G b ↔ x ∈ piece w (Ideal.span (Set.range f)) b)
    (ev : ∀ i, Even (w i))
    [Fintype σ] [CharZero k] [Module.Finite k A]
    (hom : ∀ i, MvPolynomial.IsWeightedHomogeneous w (f i) (d i))
    (wp : ∀ i, 0 < w i) (pos : ∀ i, 0 < d i)
include U M chart e gr ev hom wp pos

theorem collapse (n : ℕ) : (P n).d = 0 :=
  Meier.collapse (maps U M) chart e gr ev hom wp pos n

theorem ontoEdge (bound : Bounded S) : Function.Surjective (edge S) :=
  surjective S (noOut U (collapse U M chart e gr ev hom wp pos)) bound

theorem restriction (bound : Bounded S) (identify : E S 2 0 ≃ₗ[k] A)
    (i : Coh S →ₗ[k] A) (comm : ∀ x, i x = identify (edge S x)) :
    Function.Surjective i := by
  intro a
  obtain ⟨x,hx⟩ := ontoEdge U M chart e gr ev hom wp pos bound (identify.symm a)
  exact ⟨x,by rw [comm,hx,identify.apply_symm_apply]⟩
end
end R6.FilteredMeier
