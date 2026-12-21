import Standard.CupQuotient
noncomputable section
namespace Standard.Coeff
open Based VectorCup Filtration
open scoped Classical
variable {X B : TopCat.{0}} {x : X} {b : B} {q t i j : ℕ}

def fibreMul (x : X) (q t : ℕ) : HV x q →ₗ[ℚ] HV x t →ₗ[ℚ] HV x (q+t) :=
  product (LinearMap.mul ℚ ℚ) (scalar x q) (scalar x t) (scalar x (q+t))

theorem scalarFormula (a : ZV x q) (d : ZV x t) :
    (pair (LinearMap.mul ℚ ℚ) (scalar x q) (scalar x t) (scalar x (q+t)) a d).val =
      cup a.val d.val := by
  funext u
  change star (LinearMap.mul ℚ ℚ) a.val d.val u = _
  apply Finset.sum_congr rfl
  intro S _
  unfold term VectorCup.ev
  split_ifs <;> simp [mul_assoc]

theorem fibreGraph (v : HV x q) (w : HV x t) (z : HV x (q+t)) :
    fibreCup v w z ↔ fibreMul x q t v w = z := by
  constructor
  · rintro ⟨a,d,c,rfl,rfl,rfl,e⟩
    apply congrArg ((RV x (q+t)).mkQ)
    exact Subtype.ext ((scalarFormula a d).trans e.symm)
  · rintro rfl
    obtain ⟨a,rfl⟩ := (RV x q).mkQ_surjective v
    obtain ⟨d,rfl⟩ := (RV x t).mkQ_surjective w
    exact ⟨a,d,_,rfl,rfl,rfl,scalarFormula a d⟩

variable (h : SimplyConnectedSpace B) (T : ∀ r, System b (HV x r))

def localMul (i q j t : ℕ) :
    LocalH (T q) i →ₗ[ℚ] LocalH (T t) j →ₗ[ℚ] LocalH (T (q+t)) (i+j) :=
  product (fibreMul x q t) (system h (T q) i) (system h (T t) j) (system h (T (q+t)) (i+j))

def rep (a : localCycles (T q) i) (d : localCycles (T t) j) :
    localCycles (T (q+t)) (i+j) :=
  pair (fibreMul x q t) (system h (T q) i) (system h (T t) j) (system h (T (q+t)) (i+j)) a d

include h in
theorem graph (a : localCycles (T q) i) (d : localCycles (T t) j)
    (c : localCycles (T (q+t)) (i+j)) :
    localCup (T t) a.val d.val c.val ↔
    ∀ u, based b u → c.val u = (rep h T a d).val u := by
  constructor
  · intro l u hu
    obtain ⟨v,hv,e⟩ := l u hu
    rw [e]
    change _ = star (fibreMul x q t) a.val d.val u
    apply Finset.sum_congr rfl
    intro S _
    unfold term VectorCup.ev
    by_cases hs : S.card = i
    · have ht : (Sᶜ : Finset (Fin (i+j))).card = j := by
        rw [Finset.card_compl,Fintype.card_fin,hs];omega
      have eq := (fibreGraph _ _ _).mp (hv S hs ht)
      simp only [trivial h,LinearEquiv.refl_symm,LinearEquiv.refl_apply] at eq
      simp only [if_pos hs,dif_pos hs,dif_pos ht,eq]
    · simp [hs]
  · intro e u hu
    refine ⟨fun S => fibreMul x q t (VectorCup.ev a.val u S 0) (VectorCup.ev d.val u Sᶜ 1),?_,?_⟩
    · intro S hs ht
      rw [fibreGraph]
      simp only [trivial h,LinearEquiv.refl_symm,LinearEquiv.refl_apply,VectorCup.ev,dif_pos hs,dif_pos ht]
    · rw [e u hu]
      change star (fibreMul x q t) a.val d.val u = _
      apply Finset.sum_congr rfl
      intro S _
      by_cases hs : S.card = i
      · simp only [term,if_pos hs]
      · simp [term,VectorCup.ev,hs]

set_option maxHeartbeats 800000 in
theorem value (a : localCycles (T q) i) (d : localCycles (T t) j)
    (c : localCycles (T (q+t)) (i+j)) (l : localCup (T t) a.val d.val c.val) :
    localMul h T i q j t ((cob (T q) i).mkQ a) ((cob (T t) j).mkQ d) =
      (cob (T (q+t)) (i+j)).mkQ c := by
  let A := descent (LinearEquiv.refl ℚ (LocalH (T (q+t)) (i+j)))
  exact unbased A (rep h T a d) c (fun u hu => ((graph h T a d c).mp l u hu).symm)

include h in
theorem uniqueClass (v : LocalH (T q) i) (w : LocalH (T t) j) :
    ∃! z : LocalH (T (q+t)) (i+j),
      ∃ (a : localCycles (T q) i) (d : localCycles (T t) j) (c : localCycles (T (q+t)) (i+j)),
      (cob (T q) i).mkQ a = v ∧ (cob (T t) j).mkQ d = w ∧ (cob (T (q+t)) (i+j)).mkQ c = z ∧
      localCup (T t) a.val d.val c.val := by
  refine ⟨localMul h T i q j t v w,?_,?_⟩
  · obtain ⟨a,rfl⟩ := (cob (T q) i).mkQ_surjective v
    obtain ⟨d,rfl⟩ := (cob (T t) j).mkQ_surjective w
    exact ⟨a,d,rep h T a d,rfl,rfl,rfl,(graph h T _ _ _).mpr (fun _ _ => rfl)⟩
  · rintro _ ⟨a,d,c,rfl,rfl,rfl,l⟩
    exact (value h T a d c l).symm
end Standard.Coeff
