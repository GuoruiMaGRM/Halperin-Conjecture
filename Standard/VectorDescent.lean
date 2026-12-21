import Standard.VectorRule
noncomputable section
namespace Standard.VectorCup
open Coeff Filtration
variable {N m n : ℕ} {X : TopCat.{0}} {x : X}
variable {U V W : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]
def normed (a : Cube X m → U) := ∀ u, degenerate u → a u = 0
def zeroOn (x : X) (a : Cube X m → U) := ∀ u, based x u → a u = 0
variable (P : U →ₗ[ℚ] V →ₗ[ℚ] W) {a a' : Cube X m → U} {b b' : Cube X n → V}
theorem normal (ha : normed a) (hb : normed b) : normed (star (N:=N) P a b) := by
  rintro u ⟨i,top,d⟩
  apply Finset.sum_eq_zero
  intro s _
  unfold term ev
  split_ifs with hs ht
  · by_cases e : i ∈ s
    · rw [ha _ (sideDegenerate hs i e top d 0),map_zero,LinearMap.zero_apply,smul_zero]
    · rw [hb _ (sideDegenerate ht i (Finset.mem_compl.mpr e) top d 1),map_zero,smul_zero]
  all_goals simp

theorem leftZero (b : Cube X n → V) (h : zeroOn x a) :
    zeroOn x (star (N:=N) P a b) := by
  intro u hu
  apply Finset.sum_eq_zero
  intro s _
  unfold term ev
  split_ifs with hs ht
  · simp [h _ (sideBased hs hu (a:=0) (.inl rfl))]
  all_goals simp

theorem rightZero (a : Cube X m → U) (h : zeroOn x b) :
    zeroOn x (star (N:=N) P a b) := by
  intro u hu
  apply Finset.sum_eq_zero
  intro s _
  unfold term ev
  split_ifs with hs ht
  · simp [h _ (sideBased ht hu (a:=1) (.inr rfl))]
  all_goals simp

theorem closed (ha : zeroOn x (differential U m a)) (hb : zeroOn x (differential V n b)) :
    zeroOn x (differential W N (star P a b)) := by
  intro u hu
  rw [← globalRule,leftZero P b ha u hu,rightZero P a hb u hu,smul_zero,zero_add]

theorem subLeft (a a' : Cube X m → U) (b : Cube X n → V) (u : Cube X N) :
    star P (a-a') b u = star P a b u - star P a' b u := by
  unfold star
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  unfold term ev
  split_ifs <;> simp [map_sub,smul_sub]

theorem subRight (a : Cube X m → U) (b b' : Cube X n → V) (u : Cube X N) :
    star P a (b-b') u = star P a b u - star P a b' u := by
  unfold star
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  unfold term ev
  split_ifs <;> simp [map_sub,smul_sub]

theorem vanish (a : Cube X m → U) (h : zeroOn x a) : exactV x U m a := by
  cases m with
  | zero => exact h
  | succ m => exact ⟨0,fun _ _ => rfl,fun u hu => by simp [differential,h u hu]⟩

theorem exactLeft (ha : exactV x U m a) (nb : normed b) (hb : zeroOn x (differential V n b))
    (e : N = m+n) : exactV x W N (star P a b) := by
  cases m with
  | zero => exact vanish _ (leftZero P b ha)
  | succ m =>
    obtain ⟨g,hg,eg⟩ := ha
    rw [show N = m+n+1 by omega]
    refine ⟨star P g b,normal P hg nb,?_⟩
    intro u hu
    rw [← globalRule,rightZero P g hb u hu,smul_zero,add_zero]
    apply sub_eq_zero.mp
    rw [← subLeft]
    exact leftZero P b (fun v hv => sub_eq_zero.mpr (eg v hv)) u hu

theorem exactRight (na : normed a) (ha : zeroOn x (differential U m a))
    (hb : exactV x V n b) (e : N = m+n) : exactV x W N (star P a b) := by
  cases n with
  | zero => exact vanish _ (rightZero P a hb)
  | succ n =>
    obtain ⟨g,hg,eg⟩ := hb
    rw [show N = m+n+1 by omega]
    refine ⟨fun u => (-1:ℚ)^m • star P a g u,fun u hu => by
      dsimp only; rw [normal P na hg u hu,smul_zero],?_⟩
    intro u hu
    have eq : differential W (m+n) (fun v => (-1:ℚ)^m • star P a g v) u =
        (-1:ℚ)^m • differential W (m+n) (star P a g) u := by
      simp only [differential,← smul_sub,Finset.smul_sum,smul_comm ((-1:ℚ)^m)]
    rw [eq,← globalRule,leftZero P g ha u hu,zero_add,smul_smul,← mul_pow]
    norm_num
    apply sub_eq_zero.mp
    rw [← subRight]
    exact rightZero P a (fun v hv => sub_eq_zero.mpr (eg v hv)) u hu
end Standard.VectorCup
