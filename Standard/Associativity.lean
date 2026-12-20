import Standard.AWProduct
noncomputable section
namespace Standard.Singular
namespace AW
variable {X : TopCat.{0}} {m n k N : ℕ}

theorem segment (u : C(simplex N,X)) (l a j b : ℕ) (h : a+l ≤ N) (g : b+j ≤ l) :
    part (part u l a) j b = part u j (a+b) := by
  rw [part_eq _ _ _ g,part_eq _ _ _ h,part_eq _ _ _ (by omega),
    ContinuousMap.comp_assoc,compose]
  congr 2
  funext i
  exact Fin.ext (Nat.add_assoc a b i.val).symm

theorem identify (a : Z X m) (b : Z X n) (h : m = n) (v : ∀ l, Co X l)
    (ha : a.val = v m) (hb : b.val = v n) : putZ a = putZ b := by
  subst n
  rw [show a = b from Subtype.ext (ha.trans hb.symm)]

theorem associative (a : Z X m) (b : Z X n) (c : Z X k) :
    putZ (pair (pair a b) c) = putZ (pair a (pair b c)) := by
  apply identify _ _ (Nat.add_assoc m n k)
    (fun _ u => a.val (part u m 0) * b.val (part u n m) * c.val (part u k (m+n)))
  · funext u
    change aw (aw a.val b.val) c.val u = _
    rw [aw_eq,aw_eq,segment _ _ _ _ _ (by omega) (by omega),
      segment _ _ _ _ _ (by omega) (by omega),zero_add,zero_add]
  · funext u
    change aw a.val (aw b.val c.val) u = _
    rw [aw_eq,aw_eq,segment _ _ _ _ _ (by omega) (by omega),
      segment _ _ _ _ _ (by omega) (by omega),add_zero,mul_assoc]
end AW

open Ordinary Theta
variable {X : TopCat.{0}} {m n : ℕ}

theorem onPair (a : cycles X m) (b : cycles X n) :
    cyclesMap chain X _ (pair a b) =
      AW.pair (cyclesMap chain X m a) (cyclesMap chain X n b) :=
  Subtype.ext (multiplicative X m n ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩)

theorem project (iso : Isomorphism chain) (a : cycles X m) :
    whole (comparison chain iso) X (atom a) = putZ (cyclesMap chain X m a) :=
  wholePut (comparison chain iso) (cls a)

theorem classAssoc (iso : Isomorphism chain) : Ordinary.Associative := by
  intro X m n k a b c
  apply (whole (comparison chain iso) X).injective
  rw [project,project,onPair,onPair,onPair,onPair]
  exact AW.associative _ _ _
end Standard.Singular
