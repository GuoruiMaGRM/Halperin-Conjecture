import BranchRank
namespace R6.RamificationRows
open Polynomial IsLocalRing
noncomputable section
variable {V A I : Type} [CommRing V] [IsDomain V] [CommRing A] [IsDomain A] [Fintype I]

theorem digits {π : V} (nz : π ≠ 0) (n : ℕ) (b : Fin n → V)
    (h : π^n ∣ ∑ j, π^j.val * b j) (step : ∀ j, π ∣ b j → π^n ∣ b j) :
    ∀ j, π ∣ b j := by
  induction n with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    let r := ∑ j : Fin n, π^j.val * b j.succ
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,← Finset.mul_sum] at h
    change π * π^n ∣ b 0 + π * r at h
    have h0 : π ∣ b 0 := (dvd_add_left (dvd_mul_right π r)).mp
      (dvd_trans (dvd_mul_right π _) h)
    rw [← pow_succ'] at h
    have ht := (dvd_add_right (step 0 h0)).mp h
    rw [pow_succ'] at ht
    exact Fin.cases h0 (ih (fun j => b j.succ) ((mul_dvd_mul_iff_left nz).mp ht)
      (fun j hj => dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) (step _ hj)))

theorem descent (ψ : A[X] →+* V) (nx : ψ X ≠ 0) (y : I → V)
    (step : ∀ c : I → A[X], (∑ i, ψ (c i)*y i) = 0 → ∀ i, X ∣ c i)
    (c : I → A[X]) (rel : (∑ i, ψ (c i)*y i) = 0) : ∀ i, c i = 0 := by
  suffices aux : ∀ m : ℕ, ∀ u : I → A[X], (∀ i, u i ≠ 0 → (u i).natDegree < m) →
      (∑ i, ψ (u i)*y i) = 0 → ∀ i, u i = 0 by
    exact aux (Finset.univ.sup (fun i => (c i).natDegree) + 1) c
      (fun i _ => Nat.lt_succ_of_le (Finset.le_sup (f:=fun j => (c j).natDegree)
        (Finset.mem_univ i))) rel
  intro m
  induction m with
  | zero =>
    intro u hu _ i
    by_contra h
    exact Nat.not_lt_zero _ (hu i h)
  | succ m ih =>
    intro u hu hr
    choose z hz using step u hr
    have small (i) (hi : z i ≠ 0) : (z i).natDegree < m := by
      have t := hu i (by rw [hz]; exact mul_ne_zero X_ne_zero hi)
      rw [hz,natDegree_X_mul hi] at t
      exact Nat.lt_of_succ_lt_succ t
    simp only [hz,map_mul,mul_assoc,← Finset.mul_sum] at hr
    have done := ih z small ((mul_eq_zero.mp hr).resolve_left nx)
    intro i
    rw [hz,done,mul_zero]

variable [IsLocalRing V]
theorem rows (ψ : A[X] →+* V) (ρ : A →+* ResidueField V)
    (hc : ∀ a, residue V (ψ (C a)) = ρ a) {π : V} {e : ℕ}
    (pos : 0 < e) (nx : ψ X ≠ 0) (gen : maximalIdeal V = Ideal.span {π})
    (div : π^e ∣ ψ X) (y : I → V)
    (base : ∀ c : I → A, (∑ i, ρ (c i)*residue V (y i)) = 0 → ∀ i, c i = 0) :
    ∀ c : Fin e × I → A[X], (∑ t, ψ (c t)*(π^t.1.val*y t.2)) = 0 → ∀ t, c t = 0 := by
  have dx := dvd_trans (dvd_pow_self π pos.ne') div
  have nz : π ≠ 0 := fun h => nx (zero_dvd_iff.mp (h ▸ dx))
  have rx : residue V (ψ X) = 0 := by
    rw [residue_eq_zero_iff,gen,Ideal.mem_span_singleton]
    exact dx
  have red (q : A[X]) : residue V (ψ q) = ρ (q.coeff 0) := by
    conv_lhs => rw [← q.divX_mul_X_add,map_add,map_mul,map_add,map_mul,rx,mul_zero,zero_add,hc]
  apply descent ψ nx (fun t : Fin e × I => π^t.1.val*y t.2)
  intro c rel
  let b := fun j : Fin e => ∑ i, ψ (c (j,i))*y i
  have liftX (j) (hj : π ∣ b j) : ∀ i, X ∣ c (j,i) := by
    have z : residue V (b j) = 0 := by
      rw [residue_eq_zero_iff,gen,Ideal.mem_span_singleton]
      exact hj
    simp only [b,map_sum,map_mul,red] at z
    exact fun i => X_dvd_iff.mpr (base (fun i => (c (j,i)).coeff 0) z i)
  have z : ∑ j : Fin e, π^j.val*b j = 0 := by
    rw [Fintype.sum_prod_type] at rel
    simp only [b,Finset.mul_sum]
    exact Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      mul_left_comm _ _ _) rel
  have all := digits nz e b (by rw [z]; exact dvd_zero _) (by
    intro j hj
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
      (dvd_trans div (map_dvd ψ (liftX j hj i))) _)
  exact fun t => liftX t.1 (all t.1) t.2
end
end R6.RamificationRows
