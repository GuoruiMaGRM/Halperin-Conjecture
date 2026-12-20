import Standard.Theta
noncomputable section
namespace Standard
namespace Singular
namespace Theta
variable {X : TopCat.{0}} {n : ℕ}

theorem insertHead {A : Type} (i : Fin (n+1)) (a : A) (v : Fin (n+1) → A) :
    Fin.insertNth (α:=fun _ => A) i.succ a v 0 = v 0 := by
  simpa only [Fin.succ_succAbove_zero] using
    Fin.insertNth_apply_succAbove (α:=fun _ => A) i.succ a v 0

theorem insertTail {A : Type} (i : Fin (n+1)) (a : A) (v : Fin (n+1) → A) (j : Fin (n+1)) :
    Fin.insertNth (α:=fun _ => A) i.succ a v j.succ =
      Fin.insertNth (α:=fun _ => A) i a (fun l => v l.succ) j := by
  cases j using Fin.succAboveCases i with
  | x => simp only [Fin.insertNth_apply_same]
  | p j => rw [← Fin.succ_succAbove_succ,Fin.insertNth_apply_succAbove,
               Fin.insertNth_apply_succAbove]

theorem step (t : Box (n+1)) :
    theta (n+1) t = cone (t 0) (theta n (tail t)) := rfl

theorem ins (i : Fin (n+1)) (a : unitInterval) (t : Box (n+1)) :
    theta (n+2) (Standard.face i.succ a t) =
      cone (t 0) (theta (n+1) (Standard.face i a (tail t))) := by
  rw [step]
  have h : tail (Standard.face i.succ a t) = Standard.face i a (tail t) :=
    funext (insertTail i a t)
  rw [h,show Standard.face i.succ a t 0 = t 0 from insertHead i a t]

theorem coneFace (i : Fin (n+2)) (r : unitInterval) (v : simplex n) :
    cone r (face i v) = face i.succ (cone r v) := by
  apply Subtype.ext
  funext j
  cases j using Fin.cases with
  | zero => exact (insertHead i 0 (cone r v).val).symm
  | succ j =>
    rw [show (face i.succ (cone r v)).val j.succ = _ from insertTail i 0 (cone r v).val j]
    cases j using Fin.succAboveCases i with
    | x => simp [cone,face]
    | p k => simp [cone,face]

theorem upper (i : Fin (n+1)) (t : Box n) :
    theta (n+1) (Standard.face i 1 t) = face i.castSucc (theta n t) := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    subst i
    apply Subtype.ext
    funext j
    fin_cases j <;> norm_num [theta,cone,face,Standard.face,Fin.insertNth_zero']
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [step,faceSame]
      have e : tail (Standard.face 0 1 t) = t := by
        funext j
        simpa only [Fin.succAbove_zero] using faceOther 0 1 t j
      rw [e]
      apply Subtype.ext
      funext j
      cases j using Fin.cases <;> simp [cone,face,Fin.insertNth_zero']
    | succ i =>
      rw [ins,ih,coneFace]
      rfl

theorem lower (t : Box n) :
    theta (n+1) (Standard.face (Fin.last n) 0 t) = face (Fin.last (n+1)) (theta n t) := by
  induction n with
  | zero =>
    apply Subtype.ext
    funext j
    fin_cases j <;> norm_num [theta,cone,face,Standard.face,Fin.insertNth_zero',Fin.insertNth_last,Fin.snoc]
  | succ n ih =>
    rw [show Fin.last (n+1) = (Fin.last n).succ from rfl,ins,ih,coneFace]
    rfl

theorem lowerOther (i : Fin (n+1)) (hi : i ≠ Fin.last n)
    (t v : Box n) (e : ∀ j : Fin n, j.val+1 < n → t j = v j) :
    theta (n+1) (Standard.face i 0 t) = theta (n+1) (Standard.face i 0 v) := by
  induction n with
  | zero => exact (hi (by omega)).elim
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [step,faceSame,step (Standard.face 0 0 v),faceSame]
      apply Subtype.ext
      funext j
      cases j using Fin.cases <;> simp [cone]
    | succ i =>
      have ne : i ≠ Fin.last n := fun eq => hi (congrArg Fin.succ eq)
      have pos : 0 < n := by omega
      rw [ins,ins,e 0 (by simp; omega),ih i ne (tail t) (tail v)
        (fun j hj => e j.succ (by simp;omega))]

theorem chain : Chain := by
  intro A n a
  funext u
  let term := fun i : Fin (n+2) => (-1:ℚ)^i.val * pull A n a.val (u.comp (face i))
  change (∑ i, term i) = delta A n a.val (u.comp (theta (n+1)))
  rw [Fin.sum_univ_castSucc]
  have upperEq (i : Fin (n+1)) : (u.comp (theta (n+1))).comp (Standard.face i 1) =
      (u.comp (face i.castSucc)).comp (theta n) := ContinuousMap.ext fun t => congrArg u (upper i t)
  have lowerEq : (u.comp (theta (n+1))).comp (Standard.face (Fin.last n) 0) =
      (u.comp (face (Fin.last (n+1)))).comp (theta n) :=
    ContinuousMap.ext fun t => congrArg u (lower t)
  simp only [delta,LinearMap.coe_mk,AddHom.coe_mk,mul_sub,Finset.sum_sub_distrib]
  conv_rhs => rhs; rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _) (by
    intro i _ hi
    have de : degenerate ((u.comp (theta (n+1))).comp (Standard.face i 0)) := by
      cases n with
      | zero => exact (hi (by omega)).elim
      | succ k =>
        exact ⟨Fin.last k,Fin.le_last,fun t v e => congrArg u (lowerOther i hi t v
          (fun j hj => e j (by intro he; subst j; simp at hj)))⟩
    rw [a.property _ de,mul_zero])]
  simp only [upperEq,lowerEq,term,pull,LinearMap.coe_mk,AddHom.coe_mk,Fin.coe_castSucc,
    Fin.val_last,pow_succ]
  ring
end Theta
end Singular
end Standard
