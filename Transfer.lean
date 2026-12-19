import Init
namespace R6.Transfer
-- R6 (contractB). Each pair is a mapped coefficient and a row evaluation.
def sumProducts {T : Type} [Zero T] [Add T] [Mul T] : List (T × T) → T
  | [] => 0
  | (c,y)::xs => c*y + sumProducts xs

theorem contract {B T : Type} [Zero T] [Add T] [Mul T]
    (embed : B → T) (inR inHR : T → Prop) (inHB : B → Prop)
    (zero : inHR 0) (add : ∀ a b, inHR a → inHR b → inHR (a+b))
    (mul : ∀ a b, inHR a → inR b → inHR (a*b))
    (inter : ∀ b, inHR (embed b) → inHB b)
    (b : B) (terms : List (T × T))
    (row : embed b = sumProducts terms)
    (coeff : ∀ t ∈ terms, inHR t.1 ∧ inR t.2) : inHB b := by
  apply inter
  rw [row]
  clear row
  induction terms with
  | nil => exact zero
  | cons t ts ih =>
    obtain ⟨a,y⟩ := t
    have h := coeff (a,y) (List.Mem.head _)
    exact add _ _ (mul a y h.1 h.2) (ih (fun t ht => coeff t (List.Mem.tail _ ht)))

-- R6 (intersection), coordinatewise contraction in a free basis.
theorem coordinates {P Q I : Type} (f : P → Q) (H : P → P) (K : Q → Q)
    (base : ∀ a b, f a = K b → ∃ c, a = H c)
    (x : I → P) (y : I → Q) (h : ∀ i, f (x i) = K (y i)) :
    ∃ z : I → P, ∀ i, x i = H (z i) := by
  have t := fun i => base _ _ (h i)
  exact ⟨fun i => Classical.choose (t i), fun i => Classical.choose_spec (t i)⟩
end R6.Transfer
