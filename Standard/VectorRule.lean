import Standard.SerreEight
noncomputable section
namespace Standard.VectorCup
open Shuffle Coeff Filtration
variable {N m n : ℕ} {X : TopCat.{0}}
variable {U V W : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]
def ev (a : Cube X m → U) (u : Cube X N) (s : Finset (Fin N)) (e : unitInterval) : U :=
  if h : s.card = m then a (u.comp (side s h e)) else 0

def diff (a : Cube X m → U) (u : Cube X N) (s : Finset (Fin N)) (e : unitInterval)
    (i : Fin N) : U :=
  if h : s.card = m+1 then
    if hi : i ∈ s then
      let j := (s.orderIsoOfFin h).symm ⟨i,hi⟩
      (-1 : ℚ)^j.val • (a ((u.comp (side s h e)).comp (face j 1)) -
        a ((u.comp (side s h e)).comp (face j 0)))
    else 0
  else 0

theorem expand (a : Cube X m → U) (u : Cube X N) (s : Finset (Fin N)) (e : unitInterval) :
    ev (differential U m a) u s e = ∑ i, diff a u s e i := by
  by_cases h : s.card = m+1
  · simp only [ev,dif_pos h,differential]
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [diff,hi])]
    refine Finset.sum_bij (fun j _ => s.orderEmbOfFin h j)
      (fun j _ => s.orderEmbOfFin_mem h j)
      (fun _ _ _ _ eq => (s.orderEmbOfFin h).injective eq) ?_ ?_
    · intro i hi
      refine ⟨(s.orderIsoOfFin h).symm ⟨i,hi⟩,Finset.mem_univ _,?_⟩
      dsimp only
      rw [← Finset.coe_orderIsoOfFin_apply,OrderIso.apply_symm_apply]
    · intro j _
      have hj := s.orderEmbOfFin_mem h j
      have r : (s.orderIsoOfFin h).symm ⟨s.orderEmbOfFin h j,hj⟩ = j :=
        (s.orderIsoOfFin h).symm_apply_apply j
      simp only [diff,dif_pos h,dif_pos hj,r]
  · simp [ev,diff,h]

variable (a : Cube X m → U) (b : Cube X n → V) (u : Cube X (N+1)) (i : Fin (N+1)) (s : Finset (Fin N))

theorem diffSkip (e : unitInterval) : diff a u (skip i s) e i = 0 := by
  simp [diff,missing]

omit [Module ℚ U] in
theorem evSkip (e : unitInterval) :
    ev a u (skip i s) e = ev a (u.comp (face i e)) s e := by
  by_cases h : s.card = m
  · have d := (count i s).trans h
    simp only [ev,dif_pos d,dif_pos h,sideSkip i s h d e u]
  · simp [ev,h,count]

theorem diffTake (e : unitInterval) :
    diff a u (takeAt i s) e i = (-1 : ℚ)^(initial s i.val).card •
      (ev a (u.comp (face i 1)) s e - ev a (u.comp (face i 0)) s e) := by
  by_cases h : s.card = m
  · have d : (takeAt i s).card = m+1 := by rw [countTake,h]
    have hi : i ∈ takeAt i s := Finset.mem_insert_self _ _
    simp only [diff,dif_pos d,dif_pos hi,ev,dif_pos h,sideTake i s h d e _ u hi,
      rank,cutTake]
  · simp [ev,diff,h,countTake]

omit [Module ℚ W] in
theorem splitVec (f : Finset (Fin (N+1)) → W) :
    ∑ t, f t = ∑ s, (f (takeAt i s) + f (skip i s)) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun t => i ∈ t),Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_bij' (fun t _ => dropAt i t) (fun s _ => takeAt i s)
      (fun _ _ => Finset.mem_univ _) (by simp [takeAt]) ?_ ?_ ?_
    · intro t ht
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [takeAt,(Finset.mem_filter.mp ht).2]
      | p j => simp [memTake,dropAt]
    · intro t _
      ext j
      simp [dropAt,memTake]
    · intro t ht
      congr 1
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [takeAt,(Finset.mem_filter.mp ht).2]
      | p j => simp [memTake,dropAt]
  · refine Finset.sum_bij' (fun t _ => dropAt i t) (fun s _ => skip i s)
      (fun _ _ => Finset.mem_univ _) (by simp [missing]) ?_ ?_ ?_
    · intro t ht
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [missing,(Finset.mem_filter.mp ht).2]
      | p j => simp [mem,dropAt]
    · intro t _
      ext j
      simp [dropAt,mem]
    · intro t ht
      congr 1
      ext j
      cases j using Fin.succAboveCases i with
      | x => simp [missing,(Finset.mem_filter.mp ht).2]
      | p j => simp [mem,dropAt]

variable (P : U →ₗ[ℚ] V →ₗ[ℚ] W)
def term (P : U →ₗ[ℚ] V →ₗ[ℚ] W) (a : Cube X m → U) (b : Cube X n → V) (v : Cube X N) (t : Finset (Fin N)) :=
  (-1 : ℚ)^crossings t • P (ev a v t 0) (ev b v tᶜ 1)

def star (P : U →ₗ[ℚ] V →ₗ[ℚ] W) (a : Cube X m → U) (b : Cube X n → V) (v : Cube X N) := ∑ t, term P a b v t

def piece (t : Finset (Fin (N+1))) :=
  (-1 : ℚ)^crossings t • P (diff a u t 0 i) (ev b u tᶜ 1) +
  (-1 : ℚ)^m • ((-1 : ℚ)^crossings t • P (ev a u t 0) (diff b u tᶜ 1 i))

theorem localRule :
    piece a b u i P (takeAt i s) + piece a b u i P (skip i s) =
    (-1 : ℚ)^i.val • (term P a b (u.comp (face i 1)) s - term P a b (u.comp (face i 0)) s) := by
  simp only [piece,term,compTake,compSkip,diffTake,diffSkip,evSkip,map_zero,
    LinearMap.zero_apply,smul_zero,zero_add,add_zero]
  by_cases h : s.card = m
  · have part := partition i s
    have l : (-1 : ℚ)^crossings (takeAt i s) * (-1 : ℚ)^(initial s i.val).card =
        (-1 : ℚ)^i.val * (-1 : ℚ)^crossings s := by
      rw [← pow_add,← pow_add,signLeft]
      congr 1
      omega
    have r : (-1 : ℚ)^m * (-1 : ℚ)^crossings (skip i s) * (-1 : ℚ)^(initial sᶜ i.val).card =
        (-1 : ℚ)^i.val * (-1 : ℚ)^crossings s := by
      have le := Finset.card_le_card (Finset.filter_subset (fun j : Fin N => j.val < i.val) s)
      change (initial s i.val).card ≤ s.card at le
      have sr := signRight i s
      rw [← pow_add,← pow_add,← pow_add,
        show m + crossings (skip i s) + (initial sᶜ i.val).card =
          i.val + crossings s + 2*(m-(initial s i.val).card) by omega,pow_add,pow_mul]
      norm_num
    generalize ev a (u.comp (face i 1)) s 0 = A
    generalize ev a (u.comp (face i 0)) s 0 = C
    generalize ev b (u.comp (face i 1)) sᶜ 1 = D
    generalize ev b (u.comp (face i 0)) sᶜ 1 = B

    simp only [map_smul,LinearMap.smul_apply,smul_smul,← mul_assoc,l,r,map_sub,
      LinearMap.sub_apply,← smul_add,← smul_sub,sub_add_sub_cancel]
  · simp [ev,h]

theorem globalRule :
    star P (differential U m a) b u + (-1 : ℚ)^m • star P a (differential V n b) u =
    differential W N (star P a b) u := by
  have e : star P (differential U m a) b u + (-1 : ℚ)^m • star P a (differential V n b) u =
      ∑ t, ∑ i, piece a b u i P t := by
    simp only [star,term,piece,expand,map_sum,LinearMap.sum_apply,Finset.smul_sum,Finset.sum_add_distrib]
  rw [e,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [splitVec j]
  unfold star
  rw [← Finset.sum_sub_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun t _ => localRule a b u j t P)
end Standard.VectorCup
