import Standard.AWFaces
noncomputable section
namespace Standard.Singular
open AW
variable {X : TopCat.{0}} {n : ℕ}

theorem exchange (u : C(simplex (n+2),X)) (i j : Fin (n+2)) (h : i ≤ j) :
    (u.comp (face i.castSucc)).comp (face j) = (u.comp (face j.succ)).comp (face i) := by
  have eq : i.castSucc.succAbove ∘ j.succAbove = j.succ.succAbove ∘ i.succAbove := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply,skipVal,Fin.coe_castSucc,Fin.val_succ]
    split_ifs <;> omega
  rw [asFace,asFace,asFace,asFace,ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,
    compose,compose,eq]

theorem dSquared (a : Co X n) : d X (n+1) (d X n a) = 0 := by
  funext u
  simp only [d,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,Finset.mul_sum]
  apply triangular (n:=n+1) (fun t => (-1 : ℚ)^t.1.val *
    ((-1 : ℚ)^t.2.val * a ((u.comp (face t.1)).comp (face t.2))))
  intro i j h
  simp only [Fin.coe_castSucc,Fin.val_succ,pow_succ,exchange u i j h]
  ring

theorem boundaryClosed : B X n ≤ Z X n := by
  cases n with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨a,rfl⟩
    exact LinearMap.mem_ker.mpr (dSquared a)
end Standard.Singular
