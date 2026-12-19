import Standard.Differential
noncomputable section
namespace Standard
namespace Filtration
variable {X B : TopCat.{0}} {p : C(X,B)} {x : X} {i n : ℕ}

theorem improve (h : Collapse p x) (z : Z p x 2 i n) (k : ℕ) :
    ∃ y ∈ F p x ((i:ℤ)+1) n,
      delta X n (z.val-y) ∈ F p x ((i:ℤ)+(k:ℤ)+2) (n+1) := by
  induction k with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    have e : delta X n z.val ∈ F p x (↑(i+2 : ℕ)) (n+1) := z.property.2
    simpa using e
  | succ k ih =>
    obtain ⟨y,hy,dy⟩ := ih
    have hz : z.val-y ∈ Z p x (k+2) i n := by
      refine ⟨Submodule.sub_mem _ z.property.1 (decreasing p x (by omega : (i:ℤ) ≤ i+1) n hy),?_⟩
      change delta X n (z.val-y) ∈ F p x (↑(i+(k+2) : ℕ)) (n+1)
      convert dy using 2
    obtain ⟨v,hv,dv⟩ := (correction (k+2) i n (z.val-y)).mp
      (h (k+2) i n (by omega) ⟨_,hz⟩)
    refine ⟨y+v,Submodule.add_mem _ hy hv,?_⟩
    rw [← sub_sub]
    exact decreasing p x (by omega) _ dv

def Lift (p : C(X,B)) (x : X) : Prop :=
  ∀ i n (z : Z p x 2 i n), ∃ w ∈ F p x i n,
    z.val-w ∈ F p x ((i:ℤ)+1) n ∧ ∀ u, based x u → delta X n w u = 0

theorem liftCriterion : Collapse p x ↔ Lift p x := by
  constructor
  · intro h i n z
    obtain ⟨y,hy,dy⟩ := improve h z n
    refine ⟨z.val-y,Submodule.sub_mem _ z.property.1
      (decreasing p x (by omega : (i:ℤ) ≤ i+1) n hy),by simpa using hy,?_⟩
    exact fun u hu => topDegree p x (by omega) dy u hu
  · intro h r i n hr z
    have hz : z.val ∈ Z p x 2 i n := by
      refine ⟨z.property.1,?_⟩
      exact decreasing p x (show (↑(i+2 : ℕ) : ℤ) ≤ ↑(i+r : ℕ) by omega) _ z.property.2
    obtain ⟨w,_,hw,dw⟩ := h i n ⟨_,hz⟩
    apply (correction r i n z.val).mpr
    refine ⟨z.val-w,hw,?_⟩
    rw [sub_sub_cancel]
    exact fun u hu _ => dw u hu

theorem constantProjection (h : Collapse p x) (z : Z p x 2 0 n) :
    ∃ w ∈ F p x 0 n, (∀ u, based x u → delta X n w u = 0) ∧
      ∀ u, based x u → (∀ s t, p (u s) = p (u t)) → w u = z.val u := by
  obtain ⟨w,hw,e,dw⟩ := liftCriterion.mp h 0 n z
  refine ⟨w,hw,dw,?_⟩
  intro u hu c
  exact (sub_eq_zero.mp (e u hu (.inr ⟨0,by norm_num,fun s t _ => c s t⟩))).symm
end Filtration
end Standard
