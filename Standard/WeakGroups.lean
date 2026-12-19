import Standard.Signed
noncomputable section
namespace Standard
variable {X Y : TopCat.{0}} (c : C(X,Y)) (w : weak c) (x : X) (n : ℕ)
include w

def groupMap (w : weak c) (x : X) (n : ℕ) :
    HomotopyGroup.Pi (n+1) X x → HomotopyGroup.Pi (n+1) Y (c x) :=
  Quotient.map (post c) (fun a b => ((w.2.2 x n).1 a b).mpr)

theorem groupBij : Function.Bijective (groupMap c w x n) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | _ p =>
      induction b using Quotient.inductionOn with
      | _ q =>
        intro h
        exact Quotient.sound (((w.2.2 x n).1 p q).mp (Quotient.exact h))
  · intro b
    induction b using Quotient.inductionOn with
    | _ q =>
      obtain ⟨p,hp⟩ := (w.2.2 x n).2 q
      exact ⟨⟦p⟧,Quotient.sound hp⟩

def groupIso (w : weak c) (x : X) (n : ℕ) :
    HomotopyGroup.Pi (n+1) X x ≃* HomotopyGroup.Pi (n+1) Y (c x) where
  toEquiv := Equiv.ofBijective _ (groupBij c w x n)
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ p =>
      induction b using Quotient.inductionOn with
      | _ q =>
        change groupMap c w x n (((· * ·) : _ → _ → HomotopyGroup.Pi (n+1) X x) ⟦p⟧ ⟦q⟧) = groupMap c w x n ⟦p⟧ * groupMap c w x n ⟦q⟧
        rw [HomotopyGroup.mul_spec (i := 0)]
        change ⟦post c (GenLoop.transAt 0 q p)⟧ =
          ((· * ·) : _ → _ → HomotopyGroup.Pi (n+1) Y (c x)) ⟦post c p⟧ ⟦post c q⟧
        rw [HomotopyGroup.mul_spec (i := 0)]
        apply congrArg (Quotient.mk _)
        apply Subtype.ext
        ext t
        simp only [post,GenLoop.transAt,GenLoop.copy,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
        split <;> rfl

def rationalIso (w : weak c) (x : X) (n : ℕ) : ratPi X x n ≃ₗ[ℚ] ratPi Y (c x) n := by
  let e := (groupIso c w x (n+1)).toAdditive.toIntLinearEquiv
  let g := (e.lTensor ℚ).toAddEquiv
  exact { g with map_smul' := map_rat_smul g }


open CategoryTheory
theorem transferSC (sy : SimplyConnectedSpace Y) : SimplyConnectedSpace X := by
  refine simply_connected_iff_paths_homotopic.mpr ⟨w.1,?_⟩
  intro a b
  let A : FundamentalGroupoid X := ⟨a⟩
  let B : FundamentalGroupoid X := ⟨b⟩
  let D : FundamentalGroupoid Y := ⟨c a⟩
  letI : Subsingleton (D ⟶ D) := (simply_connected_iff_paths_homotopic.mp sy).2 _ _
  letI : Subsingleton (FundamentalGroup Y (c a)) :=
    ⟨fun p q => CategoryTheory.Iso.ext (Subsingleton.elim (α := D ⟶ D) _ _)⟩
  let e := (HomotopyGroup.pi1EquivFundamentalGroup (x := a)).symm.trans
    ((groupIso c w a 0).toEquiv.trans HomotopyGroup.pi1EquivFundamentalGroup)
  letI : Subsingleton (FundamentalGroup X a) := e.injective.subsingleton
  change Subsingleton (A ⟶ B)
  constructor
  intro u v
  apply (cancel_mono (inv u)).mp
  have eq := Subsingleton.elim (α := FundamentalGroup X a)
    (asIso (u ≫ inv u)) (asIso (v ≫ inv u))
  exact congrArg (fun t : A ≅ A => t.hom) eq
end Standard
