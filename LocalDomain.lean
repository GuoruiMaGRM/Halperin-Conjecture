import ReducedFibre
namespace R6.LocalDomain
open TwoStep ReducedFibre
noncomputable section
variable {E R V : Type} [CommRing E] [CommRing R] [CommRing V]

theorem separate [IsArtinianRing E] [IsReduced E] (x y : E) (h : x*y = 0) :
    ∃ e : E, e^2 = e ∧ (1-e)*x = 0 ∧ e*y = 0 := by
  classical
  let f := IsArtinianRing.equivPi E
  let d := fun i : MaximalSpectrum E => if f x i = 0 then (0 : E ⧸ i.asIdeal) else 1
  refine ⟨f.symm d, f.injective ?_, f.injective ?_, f.injective ?_⟩
  · rw [map_pow,RingEquiv.apply_symm_apply]
    funext i
    simp only [Pi.pow_apply,d]
    split <;> simp
  · rw [map_mul,map_sub,map_one,RingEquiv.apply_symm_apply,map_zero]
    funext i
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,Pi.zero_apply,d]
    split <;> simp_all
  · rw [map_mul,RingEquiv.apply_symm_apply,map_zero]
    funext i
    have eq := congrFun (show f x * f y = 0 by rw [← map_mul,h,map_zero]) i
    change f x i * f y i = 0 at eq
    change d i * f y i = 0
    unfold d
    split
    · exact zero_mul _
    · next ne => rw [(mul_eq_zero.mp eq).resolve_left ne,mul_zero]

theorem integral [Algebra R E] (e : E) (he : e^2 = e) : IsIntegral R e := by
  refine ⟨Polynomial.X^2 - Polynomial.X, Polynomial.monic_X_pow_sub ?_,?_⟩
  · exact Polynomial.degree_X_le.trans_lt (by norm_num)
  · change Polynomial.aeval e ((Polynomial.X : Polynomial R)^2 - Polynomial.X) = 0
    rw [map_sub,map_pow,Polynomial.aeval_X,he,sub_self]

theorem partition [IsArtinianRing E] [IsReduced E] [Algebra R E]
    (x y : integralClosure R E) (h : x*y = 0) :
    ∃ e : integralClosure R E, (1-e)*x = 0 ∧ e*y = 0 := by
  obtain ⟨e,he,hx,hy⟩ := separate (x:E) (y:E) (congrArg Subtype.val h)
  exact ⟨⟨e,integral e he⟩,Subtype.ext hx,Subtype.ext hy⟩

theorem domain [Algebra R V] [IsLocalRing V] (W : Submonoid R) [IsLocalization W V]
    (sep : ∀ x y : R, x*y = 0 → ∃ e : R, (1-e)*x = 0 ∧ e*y = 0) :
    IsDomain V := by
  suffices nd : NoZeroDivisors V from NoZeroDivisors.to_isDomain V
  constructor
  intro x y h
  let f := algebraMap R V
  obtain ⟨⟨a,s⟩,ea⟩ := IsLocalization.surj W x
  obtain ⟨⟨b,t⟩,eb⟩ := IsLocalization.surj W y
  change x * f s.val = f a at ea
  change y * f t.val = f b at eb
  have z : f (a*b) = f 0 := by
    rw [map_mul,← ea,← eb,mul_mul_mul_comm,h,zero_mul,map_zero]
  obtain ⟨u,hu⟩ := (IsLocalization.eq_iff_exists W V).mp z
  rw [mul_zero,← mul_assoc] at hu
  obtain ⟨e,hx,hy⟩ := sep _ _ hu
  have ux := IsLocalization.map_units V s
  have uy := IsLocalization.map_units V t
  have uu := IsLocalization.map_units V u
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (show IsUnit (f (1-e) + f e) by rw [← map_add,sub_add_cancel,map_one]; exact isUnit_one) with l|r
  · left
    have q := congrArg f hx
    rw [map_mul,map_mul,← ea,map_zero] at q
    exact ux.mul_right_cancel (by rw [zero_mul]; exact uu.mul_left_cancel (by
      rw [mul_zero]; exact l.mul_left_cancel (by rw [mul_zero]; exact q)))
  · right
    have q := congrArg f hy
    rw [map_mul,← eb,map_zero] at q
    exact uy.mul_right_cancel (by rw [zero_mul]; exact r.mul_left_cancel (by rw [mul_zero]; exact q))

variable {B : Type} [CommRing B] {h : B} (D : Pair B h)
theorem atMaximal (M : MaximalSpectrum (closure D)) :
    IsDomain (Localization.AtPrime M.asIdeal) := by
  letI := reducedArtinian D
  letI := TwoStep.reduced D
  exact domain (V:=Localization.AtPrime M.asIdeal) M.asIdeal.primeCompl (partition (R:=D.R) (E:=D.E))
end
end R6.LocalDomain
