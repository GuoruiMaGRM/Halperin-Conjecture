import Standard.Shuffle
noncomputable section
namespace Standard
namespace Shuffle
variable {N m n : ℕ} {X : TopCat.{0}}

def ev (a : Raw X m) (u : Cube X N) (s : Finset (Fin N)) (e : unitInterval) : ℚ :=
  if h : s.card = m then a (u.comp (side s h e)) else 0

def diff (a : Raw X m) (u : Cube X N) (s : Finset (Fin N)) (e : unitInterval)
    (i : Fin N) : ℚ :=
  if h : s.card = m+1 then
    if hi : i ∈ s then
      let j := (s.orderIsoOfFin h).symm ⟨i,hi⟩
      (-1 : ℚ)^j.val * (a ((u.comp (side s h e)).comp (face j 1)) -
        a ((u.comp (side s h e)).comp (face j 0)))
    else 0
  else 0

theorem expand (a : Raw X m) (u : Cube X N) (s : Finset (Fin N)) (e : unitInterval) :
    ev (delta X m a) u s e = ∑ i, diff a u s e i := by
  by_cases h : s.card = m+1
  · simp only [ev,dif_pos h,delta,LinearMap.coe_mk,AddHom.coe_mk]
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

variable (a : Raw X m) (b : Raw X n) (u : Cube X (N+1)) (i : Fin (N+1)) (s : Finset (Fin N))

theorem diffSkip (e : unitInterval) : diff a u (skip i s) e i = 0 := by
  simp [diff,missing]

theorem evSkip (e : unitInterval) :
    ev a u (skip i s) e = ev a (u.comp (face i e)) s e := by
  by_cases h : s.card = m
  · have d := (count i s).trans h
    simp only [ev,dif_pos d,dif_pos h,sideSkip i s h d e u]
  · simp [ev,h,count]

theorem diffTake (e : unitInterval) :
    diff a u (takeAt i s) e i = (-1 : ℚ)^(initial s i.val).card *
      (ev a (u.comp (face i 1)) s e - ev a (u.comp (face i 0)) s e) := by
  by_cases h : s.card = m
  · have d : (takeAt i s).card = m+1 := by rw [countTake,h]
    have hi : i ∈ takeAt i s := Finset.mem_insert_self _ _
    simp only [diff,dif_pos d,dif_pos hi,ev,dif_pos h,sideTake i s h d e _ u hi,
      rank,cutTake]
  · simp [ev,diff,h,countTake]

def term (a : Raw X m) (b : Raw X n) (v : Cube X N) (t : Finset (Fin N)) :=
  (-1 : ℚ)^crossings t * ev a v t 0 * ev b v tᶜ 1

def star (a : Raw X m) (b : Raw X n) (v : Cube X N) := ∑ t, term a b v t

theorem asCup (v : Cube X (m+n)) : star a b v = cup a b v := by
  apply Finset.sum_congr rfl
  intro t _
  unfold term ev
  split_ifs <;> simp

def piece (t : Finset (Fin (N+1))) :=
  (-1 : ℚ)^crossings t * diff a u t 0 i * ev b u tᶜ 1 +
  (-1 : ℚ)^m * ((-1 : ℚ)^crossings t * ev a u t 0 * diff b u tᶜ 1 i)

theorem localRule :
    piece a b u i (takeAt i s) + piece a b u i (skip i s) =
    (-1 : ℚ)^i.val * (term a b (u.comp (face i 1)) s - term a b (u.comp (face i 0)) s) := by
  simp only [piece,term,compTake,compSkip,diffTake,diffSkip,evSkip,mul_zero,zero_mul,
    zero_add,add_zero]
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
    calc
      _ = ((-1 : ℚ)^crossings (takeAt i s) * (-1 : ℚ)^(initial s i.val).card) * ((A-C)*D) +
          ((-1 : ℚ)^m * (-1 : ℚ)^crossings (skip i s) * (-1 : ℚ)^(initial sᶜ i.val).card) *
            (C*(D-B)) := by ring
      _ = _ := by rw [l,r]; ring
  · simp [ev,h]

theorem globalRule :
    star (delta X m a) b u + (-1 : ℚ)^m * star a (delta X n b) u =
    ∑ i, (-1 : ℚ)^i.val * (star a b (u.comp (face i 1)) - star a b (u.comp (face i 0))) := by
  have e : star (delta X m a) b u + (-1 : ℚ)^m * star a (delta X n b) u =
      ∑ t, ∑ i, piece a b u i t := by
    simp only [star,term,piece,expand,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib]
  rw [e,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [splitSum j]
  unfold star
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => localRule a b u j t)
end Shuffle

variable {X : TopCat.{0}} {m n : ℕ}

def prodAt (a : Raw X m) (b : Raw X n) (N : ℕ) : Raw X N := Shuffle.star a b

theorem prodCup (a : Raw X m) (b : Raw X n) : prodAt a b (m+n) = cup a b :=
  funext (Shuffle.asCup a b)

theorem leibniz (a : Raw X m) (b : Raw X n) :
    delta X (m+n) (cup a b) =
      prodAt (delta X m a) b (m+n+1) + (-1 : ℚ)^m • prodAt a (delta X n b) (m+n+1) := by
  funext u
  simp only [← prodCup,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (Shuffle.globalRule a b u).symm
end Standard
