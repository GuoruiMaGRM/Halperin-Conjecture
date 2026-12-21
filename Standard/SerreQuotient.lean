import Standard.LocalClasses
noncomputable section
namespace Standard.SerreQuotient
open R6.SerreSpaces Coeff SerreEight
variable (f : Fibration) (x : fibre f)
abbrev E (i q : ℕ) := Page f x i (i+q)
abbrev PropositionSix (T : Systems f x) := ∀ i q, E f x i q ≃ₗ[ℚ] LocalH (T q) i

def shift {i m n : ℕ} (e : m = n) (u : Page f x i m) : Page f x i n := e ▸ u

theorem putShift {i m n : ℕ} (e : m = n) (u : Page f x i m) :
    Vertex.put f.p x.val 2 i n (shift f x e u) = Vertex.put f.p x.val 2 i m u := by
  subst n
  rfl

def mul (i q j t : ℕ) (a : E f x i q) (d : E f x j t) : E f x (i+j) (q+t) :=
  shift f x (show (i+q)+(j+t) = (i+j)+(q+t) by omega)
    (Vertex.product f.p x.val 2 i j (i+q) (j+t) a d)

/-- Serre II §8, formula (5) and Theorem 3, on cohomology classes. -/
def TheoremThree (h : SimplyConnectedSpace f.base) (T : Systems f x)
    (e : PropositionSix f x T) : Prop :=
  ∀ i q j t (a : E f x i q) (d : E f x j t),
    e (i+j) (q+t) (mul f x i q j t a d) =
      (-1:ℚ)^(q*j) • localMul h T i q j t (e i q a) (e j t d)

/-- The joint assertion for the same isomorphism, with no choice of
representatives, finite-dimensionality requirement or tensor map. -/
def source : Prop :=
  ∀ (g : Fibration) (y : fibre g), PathConnectedSpace (fibre g) →
    SerreLifting.ConditionR g.p → ∀ h : SimplyConnectedSpace g.base,
      ∃ (T : Systems g y) (e : PropositionSix g y T), TheoremThree g y h T e

theorem toCycles (law : source) : SerreEight.source := by
  intro g y p r h
  obtain ⟨T,e,L⟩ := law g y p r h
  refine ⟨T,fun i q => descent (e i q),?_⟩
  intro i q j t a d c rel
  rw [← putShift g y (show (i+q)+(j+t) = (i+j)+(q+t) by omega),← map_smul]
  apply congrArg (Vertex.put g.p y.val 2 (i+j) ((i+j)+(q+t)))
  apply (e (i+j) (q+t)).injective
  rw [map_smul,descentClass]
  exact (L i q j t ((descent (e i q)).send a) ((descent (e j t)).send d)).trans (by
    rw [descentClass,descentClass,value h T a d c rel])
end Standard.SerreQuotient
