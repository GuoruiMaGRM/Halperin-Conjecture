import Standard.ThetaCup
noncomputable section
namespace Standard
namespace Singular
namespace AW
open Theta
variable {X : TopCat.{0}} {k l m n N : ℕ}

theorem compose (f : Fin (l+1) → Fin (N+1)) (g : Fin (k+1) → Fin (l+1)) :
    (embed f).comp (embed g) = embed (f ∘ g) := by
  apply ContinuousMap.ext
  intro v
  apply Subtype.ext
  funext j
  simp only [embed,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  have rule (p : Prop) [Decidable p] (w : Fin (k+1) → ℝ) :
      (if p then ∑ i, w i else 0) = ∑ i, if p then w i else 0 := by by_cases hp : p <;> simp [hp]
  simp_rw [rule]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (g i) (Finset.mem_univ _)]
  · simp
  · intro a _ ne; simp [Ne.symm ne]

theorem asFace (i : Fin (k+2)) : face i = embed i.succAbove := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  funext j
  cases j using Fin.succAboveCases i with
  | x =>
    rw [embedOff _ _ _ (fun j => Fin.succAbove_ne _ _)]
    exact Fin.insertNth_apply_same (α:=fun _ => ℝ) i 0 t.val
  | p j =>
    rw [embedAt _ (Fin.succAbove_right_injective) _ j]
    exact Fin.insertNth_apply_succAbove (α:=fun _ => ℝ) i 0 t.val j

def atIndex (N : ℕ) (k : ℕ) : Fin (N+1) := ⟨min k N,by omega⟩
def part (u : C(simplex N,X)) (l : ℕ) (a : ℕ) : C(simplex l,X) :=
  u.comp (embed (fun j => atIndex N (a+j.val)))

theorem part_eq (u : C(simplex N,X)) (l a : ℕ) (h : a+l ≤ N) :
    part u l a = u.comp (embed (fun j : Fin (l+1) => ⟨a+j.val,by omega⟩)) := by
  unfold part
  congr 2
  funext i
  exact Fin.ext (min_eq_left (by omega))

theorem aw_eq (a : Co X m) (b : Co X n) (u : C(simplex (m+n),X)) :
    aw a b u = a (part u m 0) * b (part u n m) := by
  rw [part_eq _ _ _ (by omega),part_eq _ _ _ (by omega)]
  simp only [aw,zero_add]

theorem skipVal (i : Fin (k+1)) (j : Fin k) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val+1 := by
  simp only [Fin.succAbove,Fin.lt_def,Fin.coe_castSucc,Fin.val_succ]
  split <;> rfl

theorem partFace (u : C(simplex (N+1),X)) (i : Fin (N+2))
    (l a : ℕ) (h : a+l ≤ N) :
    part (u.comp (face i)) l a =
    u.comp (embed (fun j : Fin (l+1) => i.succAbove ⟨a+j.val,by omega⟩)) := by
  rw [part_eq _ _ _ h,asFace,ContinuousMap.comp_assoc,compose]
  rfl

theorem facePart (u : C(simplex N,X)) (i : Fin (l+2))
    (a : ℕ) (h : a+(l+1) ≤ N) :
    (part u (l+1) a).comp (face i) =
    u.comp (embed (fun j : Fin (l+1) => ⟨a+(i.succAbove j).val,by have := (i.succAbove j).isLt;omega⟩)) := by
  rw [part_eq _ _ _ h,asFace,ContinuousMap.comp_assoc,compose]
  rfl

def lo (n : ℕ) (i : Fin (m+1)) : Fin (m+n+2) := ⟨i.val,by omega⟩
def hi (m : ℕ) (j : Fin (n+1)) : Fin (m+n+2) := ⟨m+1+j.val,by omega⟩

theorem splitSum (f : Fin (m+n+2) → ℚ) :
    ∑ i, f i = (∑ i : Fin (m+1), f (lo n i)) + ∑ j : Fin (n+1), f (hi m j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i.val ≤ m)]
  congr 1
  · symm
    apply Finset.sum_bij (fun i _ => lo n i)
    · intro i _; simp [lo];omega
    · intro i _ j _ e;exact Fin.ext (congrArg (fun k : Fin (m+n+2) => k.val) e)
    · intro i h
      have b := (Finset.mem_filter.mp h).2
      exact ⟨⟨i.val,by omega⟩,Finset.mem_univ _,rfl⟩
    · intros;rfl
  · symm
    apply Finset.sum_bij (fun i _ => hi m i)
    · intro i _;simp [hi];omega
    · intro i _ j _ e
      have a : m+1+i.val = m+1+j.val := congrArg (fun k : Fin (m+n+2) => k.val) e
      omega
    · intro i h
      have b := (Finset.mem_filter.mp h).2
      exact ⟨⟨i.val-(m+1),by omega⟩,Finset.mem_univ _,Fin.ext (by simp [hi];omega)⟩
    · intros;rfl
end AW
end Singular
end Standard
