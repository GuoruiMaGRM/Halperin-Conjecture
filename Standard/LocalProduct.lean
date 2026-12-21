import Standard.Identification
noncomputable section
namespace Standard.Coeff
open Based Filtration
open scoped Classical
variable {B X : TopCat.{0}} {b : B} {x : X} {i j q t : ℕ}

/-- Cup product on the fibre, specified solely by cubical representatives. -/
def fibreCup (v : HV x q) (w : HV x t) (z : HV x (q+t)) : Prop :=
  ∃ (a : ZV x q) (d : ZV x t) (c : ZV x (q+t)),
    (RV x q).mkQ a = v ∧ (RV x t).mkQ d = w ∧ (RV x (q+t)).mkQ c = z ∧
    c.val = cup a.val d.val

theorem scaled (v : ZV x q) (w : ZV x t) (z : ZV x (q+t))
    (hz : z.val = cup v.val w.val) (r s : ℚ) :
    fibreCup (r • (RV x q).mkQ v) (s • (RV x t).mkQ w) ((r*s) • (RV x (q+t)).mkQ z) := by
  refine ⟨r • v,s • w,(r*s) • z,map_smul _ _ _,map_smul _ _ _,map_smul _ _ _,?_⟩
  change (r*s) • z.val = cup (r • v.val) (s • w.val)
  rw [hz]
  funext u
  simp only [cup,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> ring

def diagonal {m : ℕ} (u : Cube B m) (hu : based b u) (S : Finset (Fin m)) : Path b b where
  toFun r := u fun k => if k ∈ S then r else 0
  continuous_toFun := by
    apply u.continuous.comp
    apply continuous_pi
    intro k
    by_cases e : k ∈ S
    · simp only [e,if_true];exact continuous_id
    · simp only [e,if_false];exact continuous_const
  source' := hu _ fun k => by simp
  target' := hu _ fun k => by by_cases e : k ∈ S <;> simp [e]

attribute [local instance] Path.Homotopic.setoid
/-- Serre II §§1,8. The unsigned cup with the H*(F)-valued local system.
The separate sign of (5) is applied in TheoremThree. -/
def localCup (T : System b (HV x t)) (a : Cube B i → HV x q) (d : Cube B j → HV x t)
    (c : Cube B (i+j) → HV x (q+t)) : Prop :=
  ∀ u (hu : based b u), ∃ v : Finset (Fin (i+j)) → HV x (q+t),
    (∀ S (hs : S.card = i) (ht : (Sᶜ : Finset (Fin (i+j))).card = j),
      fibreCup (a (u.comp (side S hs 0)))
        ((T (FundamentalGroup.fromPath ⟦diagonal u hu S⟧)).symm (d (u.comp (side Sᶜ ht 1)))) (v S)) ∧
    c u = ∑ S : Finset (Fin (i+j)), if S.card = i then (-1:ℚ)^crossings S • v S else 0

theorem simpleCup (h : SimplyConnectedSpace B) (T : System b (HV x t))
    (a : ZV b i) (d : ZV b j) (c : ZV b (i+j)) (hc : c.val = cup a.val d.val)
    (v : ZV x q) (w : ZV x t) (z : ZV x (q+t)) (hz : z.val = cup v.val w.val) :
    localCup T (fun u => a.val u • (RV x q).mkQ v) (fun u => d.val u • (RV x t).mkQ w)
      (fun u => c.val u • (RV x (q+t)).mkQ z) := by
  intro u hu
  let term (S : Finset (Fin (i+j))) := if hs : S.card = i then
    if ht : (Sᶜ : Finset (Fin (i+j))).card = j then
      (a.val (u.comp (side S hs 0))*d.val (u.comp (side Sᶜ ht 1))) • (RV x (q+t)).mkQ z
    else 0 else 0
  refine ⟨term,?_,?_⟩
  · intro S hs ht
    simp only [term,dif_pos hs,dif_pos ht,trivial h,LinearEquiv.refl_symm,LinearEquiv.refl_apply]
    exact scaled v w z hz _ _
  · simp only [hc,cup,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro S _
    unfold term
    split_ifs <;> simp [smul_smul,mul_assoc]
end Standard.Coeff
