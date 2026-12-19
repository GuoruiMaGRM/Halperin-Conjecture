import Halperin
namespace ReverseAudit
open R6 MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {w d : Fin n → ℕ} {f : Fin n → MvPolynomial (Fin n) k}
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i)) (wp : ∀ i, 0 < w i)
    (pos : ∀ i, 0 < d i) (fin : Module.Finite k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)))
include hom wp pos fin

theorem charZero [CharZero k] (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f))) (h : ∀ m : ℕ, ∀ x : (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)), Concrete.grade w (Ideal.span (Set.range f)) m x →
        Concrete.grade w (Ideal.span (Set.range f)) ((m:ℤ)-s) (δ x)) : δ = 0 := by
  apply MainA.vanish hom wp pos fin s hs δ
  intro m x hx
  by_cases hm : m < 0
  · rw [Concrete.grade,if_pos hm] at hx
    rw [hx,map_zero]
    exact Grading.gradeZero _ _ _
  · have e : (m.toNat : ℤ) = m := by omega
    simpa only [e] using h m.toNat x (by rwa [e])

theorem charPositive {p : ℕ} [CharP k p] (lt : Module.finrank k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) < p)
    (s : ℤ) (hs : 0 < s) (δ : Derivation k (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)) (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)))
    (h : ∀ m : ℕ, ∀ x : (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)), Concrete.grade w (Ideal.span (Set.range f)) m x →
        Concrete.grade w (Ideal.span (Set.range f)) ((m:ℤ)-s) (δ x)) : δ = 0 := by
  apply MainB.vanish hom wp pos fin lt s hs δ
  intro m x hx
  by_cases hm : m < 0
  · rw [Concrete.grade,if_pos hm] at hx
    rw [hx,map_zero]
    exact Grading.gradeZero _ _ _
  · have e : (m.toNat : ℤ) = m := by omega
    simpa only [e] using h m.toNat x (by rwa [e])
end ReverseAudit
#print axioms ReverseAudit.charZero
#print axioms ReverseAudit.charPositive
#check R6.BranchTheorem.tame
#check R6.BranchLength.product
#check R6.Statements.mainA
#check R6.Statements.mainB
#check R6.HalperinConditional.halperin
#check R6.HalperinConditional.restriction
