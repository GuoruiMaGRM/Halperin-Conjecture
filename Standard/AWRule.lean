import Standard.AWFaces
noncomputable section
namespace Standard
namespace Singular
namespace AW
variable {X : TopCat.{0}} {m n : ℕ} (u : C(simplex (m+n+1),X))

theorem frontLo (i : Fin (m+1)) :
    part (u.comp (face (lo n i))) m 0 = (part u (m+1) 0).comp (face i.castSucc) := by
  rw [partFace _ _ _ _ (by omega),facePart _ _ _ (by omega)]
  congr 2
  funext j
  apply Fin.ext
  simp [skipVal,lo]

theorem backLo (i : Fin (m+1)) :
    part (u.comp (face (lo n i))) n m = part u n (m+1) := by
  rw [partFace _ _ _ _ (by omega),part_eq _ _ _ (by omega)]
  congr 2
  funext j
  apply Fin.ext
  simp only [skipVal,lo]
  split <;> omega

theorem frontHi (j : Fin (n+1)) :
    part (u.comp (face (hi m j))) m 0 = part u m 0 := by
  rw [partFace _ _ _ _ (by omega),part_eq _ _ _ (by omega)]
  congr 2
  funext i
  apply Fin.ext
  simp only [skipVal,hi]
  split <;> omega

theorem backHi (j : Fin (n+1)) :
    part (u.comp (face (hi m j))) n m = (part u (n+1) m).comp (face j.succ) := by
  rw [partFace _ _ _ _ (by omega),facePart _ _ _ (by omega)]
  congr 2
  funext i
  apply Fin.ext
  simp only [skipVal,hi,Fin.val_succ]
  split_ifs <;> omega

theorem frontEnd :
    (part u (m+1) 0).comp (face (Fin.last (m+1))) = part u m 0 := by
  rw [facePart _ _ _ (by omega),part_eq _ _ _ (by omega)]
  congr 2
  funext i
  apply Fin.ext
  simp [skipVal]

theorem backStart :
    (part u (n+1) m).comp (face 0) = part u n (m+1) := by
  rw [facePart _ _ _ (by omega),part_eq _ _ _ (by omega)]
  congr 2
  funext i
  apply Fin.ext
  simp [skipVal]
  omega

theorem rule (a : Co X m) (b : Co X n) :
    d X (m+n) (aw a b) u =
    d X m a (part u (m+1) 0) * b (part u n (m+1)) +
    (-1:ℚ)^m * (a (part u m 0) * d X n b (part u (n+1) m)) := by
  simp only [d,LinearMap.coe_mk,AddHom.coe_mk]
  conv_lhs => rw [splitSum (m:=m) (n:=n)]
  conv_rhs =>
    lhs;lhs;rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    rhs;rhs;rhs;rw [Fin.sum_univ_succ]
  simp only [aw_eq,frontLo,backLo,frontHi,backHi,frontEnd,backStart,
    Fin.coe_castSucc,Fin.val_succ,Fin.val_last,Fin.val_zero,pow_zero,one_mul,
    add_mul,mul_add,Finset.sum_mul,Finset.mul_sum]
  have el (i : Fin (m+1)) : (lo n i).val = i.val := rfl
  have er (j : Fin (n+1)) : (hi m j).val = m+(j.val+1) := by simp [hi];omega
  simp only [el,er,pow_add,mul_assoc]
  ring_nf
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring
end AW
end Singular
end Standard
