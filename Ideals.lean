import Sequence
import Weighted
namespace R6.Ideals
open Cancellation Sequence Weighted Tower RingTheory.Sequence
variable {R : Type} [CommRing R]
def entries (l : List R) : Set R := {x | x ∈ l}
abbrev cut (P l : List R) (q : ℕ) :=
  Ideal.ofList P ⊔ Ideal.ofList (l.map (fun x => x^q))

theorem spanPow (l : List R) (q : ℕ) :
    Ideal.span ((fun x => x^q) '' entries l) = Ideal.ofList (l.map (fun x => x^q)) := by
  unfold Ideal.ofList
  congr 1
  ext x
  simp only [entries,Set.mem_image,Set.mem_setOf_eq,List.mem_map]

theorem headCut (P l : List R) (a : R) (q : ℕ) :
    cut P (a::l) q = plus (cut P l q) (a^q) := by
  simp only [cut,plus,List.map_cons,Ideal.ofList_cons]
  ac_rfl

theorem nextCut (P l : List R) (a : R) {q : ℕ} (hq : 0 < q) :
    cut (P ++ [a]) l q = plus (cut P (a::l) q) a := by
  rw [headCut]
  unfold cut
  rw [Ideal.ofList_append,Ideal.ofList_singleton]
  have le : Ideal.span {a^q} ≤ Ideal.span {a} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr (dvd_pow_self a hq.ne'))
  unfold plus
  rw [sup_assoc _ (Ideal.span {a^q}),sup_eq_right.mpr le,sup_right_comm]

variable {k σ : Type} [CommRing k]
local notation "S" => MvPolynomial σ k
abbrev L (P l : List S) (q : ℕ) := trunc (Ideal.ofList P) (entries l) q

theorem toCut (P l : List S) (q : ℕ) : L P l q = cut P l q := by
  unfold L trunc
  rw [spanPow]

theorem descend (P l : List S) (a : S) {q : ℕ} (hq : 0 < q) :
    L (P ++ [a]) l q = plus (L P (a::l) q) a := by
  rw [toCut,toCut,nextCut P l a hq]

noncomputable def stageCover (P l : List S) (a : S) (q : ℕ)
    (reg : IsRegular S (P ++ a::l)) :
    Cover (S ⧸ L P (a::l) q) (fun x => Ideal.Quotient.mk (L P (a::l) q) a * x) q :=
  cover (regularTrunc P reg q) ((toCut P (a::l) q).trans (headCut P l a q))

theorem before (P l : List S) (a : S) (reg : IsRegular S (P ++ a::l)) :
    Reg (Ideal.ofList P) a :=
  (show Reg (Ideal.ofList P) a ∧ _ from fromMathlib P reg.toIsWeaklyRegular).1
end R6.Ideals
