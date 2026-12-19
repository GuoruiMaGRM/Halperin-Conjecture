import Ideals
import Rows
noncomputable section
namespace R6.Transition
open Tower Cancellation Concrete Grading Rows Ideals MvPolynomial RingTheory.Sequence
variable {k σ : Type} [CommRing k] [Fintype σ]
local notation "S" => MvPolynomial σ k
variable {w : σ → ℕ} {q : ℕ}
def Old (w : σ → ℕ) (P : List S) : Prop :=
  ∀ x ∈ entries P, ∃ b, IsWeightedHomogeneous w x b
def Later (w : σ → ℕ) (d : ℕ) (l : List S) : Prop :=
  ∀ x ∈ entries l, ∃ b, d ≤ b ∧ IsWeightedHomogeneous w x b

def Pass (P : List S) (q : ℕ) (a : S) (H K : Set S) : Prop :=
  ∀ u : σ → S ⧸ Ideal.ofList P, pairing _ q a u = 0 →
    (∀ g ∈ H, pairing _ q g u = 0) →
    ∀ b ∈ K, ∃ z, pairing _ q b u = Ideal.Quotient.mk (Ideal.ofList P) a * z

theorem factorSquare {R : Type} [CommRing R] {A B C D : Ideal R}
    (ab : A ≤ B) (ac : A ≤ C) (bd : B ≤ D) (cd : C ≤ D) (x : R ⧸ A) :
    Ideal.Quotient.factor bd (Ideal.Quotient.factor ab x) =
      Ideal.Quotient.factor cd (Ideal.Quotient.factor ac x) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem kill {R : Type} [CommRing R] (P : List R) (a : R)
    (inc : Ideal.ofList P ≤ Ideal.ofList (P ++ [a])) (x : R ⧸ Ideal.ofList P) :
    Ideal.Quotient.factor inc (Ideal.Quotient.mk _ a * x) = 0 := by
  rw [map_mul,Ideal.Quotient.factor_mk]
  have h : a ∈ Ideal.ofList (P ++ [a]) := Ideal.subset_span (by simp)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h,zero_mul]

def build (P l : List S) (f : σ → S) (i : σ) (H K : Set S) (d e : ℕ)
    (old : Old w P) (later : Later w d (f i :: l))
    (old' : Old w (P ++ [f i])) (later' : Later w e l)
    (hf : IsWeightedHomogeneous w (f i) d) (hd : 0 < d) (hq : 0 < q)
    (reg : IsRegular S (P ++ f i :: l))
    (bound : ∀ g ∈ H, ∀ j ∈ g.vars, w j ≤ d) :
    Step (stage w (entries P) (entries (f i :: l)) q d old later f H)
      (stage w (entries (P ++ [f i])) (entries l) q e old' later' f K)
      (fun j => (w j : ℤ)) q :=
  let b := Ideal.ofList P
  let c := L P (f i::l) q
  let bt := Ideal.ofList (P ++ [f i])
  let ct := L (P ++ [f i]) l q
  let bc : b ≤ c := le_sup_left
  let tau : b ≤ bt := by unfold b bt; rw [Ideal.ofList_append]; exact le_sup_left
  let red : c ≤ ct := by unfold ct; rw [descend P l (f i) hq]; exact le_sup_left
  let st : Stable w c := stableTrunc old later
  { d := d
    pos := by exact_mod_cast hd
    index := i
    h := fun (x : S ⧸ c) => Ideal.Quotient.mk c (f i) * x
    k := fun (x : S ⧸ b) => Ideal.Quotient.mk b (f i) * x
    cover := stageCover P l _ q reg
    reg := fun _ _ h => inject (before P l _ reg) h
    kz := mul_zero (Ideal.Quotient.mk b (f i))
    compat := fun x => map_mul (Ideal.Quotient.factor bc) (Ideal.Quotient.mk b (f i)) x
    graded := gradeMul hf
    project := projMul st hf
    low := stageLow old later f H (q := q)
    zeroGrade := gradeZero b w
    red := Ideal.Quotient.factor red
    tau := Ideal.Quotient.factor tau
    square := factorSquare tau bc (show bt ≤ ct from le_sup_left) red
    ker := kernel red (descend P l (f i) hq)
    redProj := projMap red st (stableTrunc old' later')
    tauGrade := gradeMap tau
    eqMul := fun j => pairMul q (f j) (Ideal.Quotient.mk c (f i))
    eqRed := fun j => pairMap red q (f j)
    oldMul := fun g => pairMul q g.val (Ideal.Quotient.mk b (f i))
    support := fun g => pairSupport hq (bound g.val g.property)
    nextEq := pairing b q (f i)
    eqGrade := pairGrade hf hq
    eqPhi := fun u => (pairMap bc q (f i) u).symm
    eqK := pairMul q (f i) (Ideal.Quotient.mk b (f i))
    nextRow := fun g => pairing b q g.val
    rowTau := fun g => pairMap tau q g.val
    tauKill := kill P (f i) tau }

theorem advanceActual (P l : List S) (f : σ → S) (i : σ) (H K : Set S) (d e : ℕ)
    (old : Old w P) (later : Later w d (f i :: l))
    (old' : Old w (P ++ [f i])) (later' : Later w e l)
    (hf : IsWeightedHomogeneous w (f i) d) (hd : 0 < d) (hq : 0 < q)
    (reg : IsRegular S (P ++ f i :: l))
    (bound : ∀ g ∈ H, ∀ j ∈ g.vars, w j ≤ d) (tr : Pass P q (f i) H K)
    (good : Good (stage w (entries P) (entries (f i :: l)) q d old later f H)
      (fun j => (w j : ℤ)) q) :
    Good (stage w (entries (P ++ [f i])) (entries l) q e old' later' f K)
      (fun j => (w j : ℤ)) q := by
  apply advance (build P l f i H K d e old later old' later' hf hd hq reg bound) _ good
  intro u eq rows g
  exact tr u eq (fun x hx => rows ⟨x,hx⟩) g.val g.property
end R6.Transition
