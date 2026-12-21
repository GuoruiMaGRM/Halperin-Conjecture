import Standard.Moving
noncomputable section
namespace Standard.Collar
local notation "I" => unitInterval
variable {n : ℕ} [NeZero n] {X : TopCat.{0}} {x y : X} {p : Path x y}
  {a b : GenLoop (Fin n) X x} {d e : GenLoop (Fin n) X y}

def Moves.join (m : Moves p a d) (k : Moves p b e) (i : Fin n) :
    Moves p (GenLoop.transAt i a b) (GenLoop.transAt i d e) := by
  let L (u : Box n) := Function.update u i (clamp (2*u i))
  let R (u : Box n) := Function.update u i (clamp (2*u i-1))
  have lc : Continuous L := continuous_id.update i (cc.comp
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))))
  have rc : Continuous R := continuous_id.update i (cc.comp
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const))
  let F (z : I × Box n) := if (z.2 i:ℝ) ≤ 1/2 then m.F (z.1,L z.2) else k.F (z.1,R z.2)
  have cf : Continuous F := by
    apply Continuous.if_le (m.F.continuous.comp (continuous_fst.prodMk (lc.comp continuous_snd)))
      (k.F.continuous.comp (continuous_fst.prodMk (rc.comp continuous_snd)))
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)) continuous_const
    intro z h
    change (z.2 i:ℝ) = 1/2 at h
    have hl : L z.2 ∈ Cube.boundary (Fin n) :=
      ⟨i,Or.inr (by rw [show L z.2 i = clamp (2*z.2 i) from Function.update_self _ _ _];exact right (by linarith))⟩
    have hr : R z.2 ∈ Cube.boundary (Fin n) :=
      ⟨i,Or.inl (by rw [show R z.2 i = clamp (2*z.2 i-1) from Function.update_self _ _ _];exact left (by linarith))⟩
    exact (m.side _ _ hl).trans (k.side _ _ hr).symm
  refine ⟨⟨F,cf⟩,?_,?_,?_⟩
  · intro u
    change F (0,u) = _
    simp only [F,m.start,k.start,GenLoop.transAt,GenLoop.coe_copy]
    rfl
  · intro u
    change F (1,u) = _
    simp only [F,m.stop,k.stop,GenLoop.transAt,GenLoop.coe_copy]
    rfl
  · intro t u hu
    let A : GenLoop (Fin n) X (p t) :=
      ⟨⟨fun v => m.F (t,v),m.F.continuous.comp (continuous_const.prodMk continuous_id)⟩,m.side t⟩
    let B : GenLoop (Fin n) X (p t) :=
      ⟨⟨fun v => k.F (t,v),k.F.continuous.comp (continuous_const.prodMk continuous_id)⟩,k.side t⟩
    exact GenLoop.boundary (GenLoop.transAt i A B) u hu

def carry (p : Path x y) (n : ℕ) [NeZero n] :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n X y :=
  Quotient.map (finish p) (fun a b => congr p a b)

theorem back (p : Path x y) (n : ℕ) [NeZero n] :
    Function.LeftInverse (carry p.symm n) (carry p n) := by
  intro u
  induction u using Quotient.inductionOn with
  | _ a => exact Quotient.sound (GenLoop.Homotopic.symm (motion p a).reverse.endpoints)

def changeGroup (p : Path x y) (n : ℕ) [NeZero n] :
    HomotopyGroup.Pi n X x ≃* HomotopyGroup.Pi n X y where
  toFun := carry p n
  invFun := carry p.symm n
  left_inv := back p n
  right_inv := by simpa [Function.RightInverse] using back p.symm n
  map_mul' := by
    intro u v
    induction u using Quotient.inductionOn with
    | _ a =>
      induction v using Quotient.inductionOn with
      | _ b =>
        change carry p n (((· * ·) : _ → _ → HomotopyGroup.Pi n X x) ⟦a⟧ ⟦b⟧) =
          ((· * ·) : _ → _ → HomotopyGroup.Pi n X y) ⟦finish p a⟧ ⟦finish p b⟧
        rw [HomotopyGroup.mul_spec (i:=0),HomotopyGroup.mul_spec (i:=0)]
        exact Quotient.sound (GenLoop.Homotopic.symm ((motion p b).join (motion p a) 0).endpoints)

def changeRat (p : Path x y) (i : ℕ) : ratPi X x i ≃ₗ[ℚ] ratPi X y i := by
  let e := (changeGroup p (i+2)).toAdditive.toIntLinearEquiv
  let g := (e.lTensor ℚ).toAddEquiv
  exact {g with map_smul' := map_rat_smul g}
end Standard.Collar
