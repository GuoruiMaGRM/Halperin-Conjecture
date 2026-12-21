import Standard.Cubes
import Mathlib.Tactic.Linarith

noncomputable section
namespace Standard.Collar
local notation "I" => unitInterval
variable {n : ℕ} [NeZero n]
def clamp (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r
theorem cc : Continuous clamp := continuous_projIcc (h:=zero_le_one)
theorem left {r : ℝ} (h : r ≤ 0) : clamp r = 0 := Set.projIcc_of_le_left _ h
theorem right {r : ℝ} (h : 1 ≤ r) : clamp r = 1 := Set.projIcc_of_right_le _ h
theorem val (t : I) : clamp t = t := Set.projIcc_val _ t

def rad (u : Box n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => min (u i : ℝ) (1-u i))
theorem cr : Continuous (rad (n:=n)) := by
  let f (i : Fin n) (u : Box n) := min (u i : ℝ) (1-u i)
  have h : Continuous (Finset.univ.inf' Finset.univ_nonempty f) :=
    Continuous.finset_inf' _ fun i _ =>
      (continuous_subtype_val.comp (continuous_apply i)).min
        (continuous_const.sub (continuous_subtype_val.comp (continuous_apply i)))
  apply h.congr
  intro u
  exact Finset.inf'_apply _ _ _
theorem nonneg (u : Box n) : 0 ≤ rad u :=
  Finset.le_inf' _ _ fun i _ => le_min (u i).2.1 (sub_nonneg.mpr (u i).2.2)
theorem rb {u : Box n} (h : u ∈ Cube.boundary (Fin n)) : rad u = 0 := by
  obtain ⟨i,hi⟩ := h
  refine le_antisymm (le_trans (Finset.inf'_le _ (Finset.mem_univ i)) ?_) (nonneg u)
  rcases hi with a|a <;> simp [a]

def stretch (t : I) (u : Box n) : Box n :=
  fun i => clamp (((u i : ℝ)-t/4)/(1-(t:ℝ)/2))
theorem den (t : I) : 0 < 1-(t:ℝ)/2 := by linarith [t.2.2]
omit [NeZero n] in
theorem cs : Continuous (fun z : I × Box n => stretch z.1 z.2) := by
  apply continuous_pi
  intro i
  exact cc.comp (Continuous.div (by fun_prop) (by fun_prop) fun z => (den z.1).ne')
omit [NeZero n] in
theorem initial (u : Box n) : stretch 0 u = u := by
  funext i
  simp [stretch,val]
theorem onSide {u : Box n} {t : I} (h : rad u ≤ (t:ℝ)/4) :
    stretch t u ∈ Cube.boundary (Fin n) := by
  obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => min (u i : ℝ) (1-u i))
  change rad u = _ at e
  rw [e] at h
  refine ⟨i,?_⟩
  rcases min_le_iff.mp h with a|a
  · exact Or.inl (left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) (den t).le))
  · exact Or.inr (right ((le_div_iff₀ (den t)).mpr (by linarith)))

variable {X : TopCat.{0}} {x y : X}
def pad (p : Path x y) (a : GenLoop (Fin n) X x) (z : I × Box n) :=
  if rad z.2 ≤ (z.1:ℝ)/4 then p (clamp ((z.1:ℝ)-4*rad z.2))
  else a (stretch z.1 z.2)
theorem cp (p : Path x y) (a : GenLoop (Fin n) X x) : Continuous (pad p a) := by
  apply Continuous.if_le _ _ (cr.comp continuous_snd) (by fun_prop)
  · intro z e
    change rad z.2 = (z.1:ℝ)/4 at e
    rw [left (by linarith : (z.1:ℝ)-4*rad z.2 ≤ 0),p.source,GenLoop.boundary a _ (onSide e.le)]
  · exact p.continuous.comp (cc.comp ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_const.mul (cr.comp continuous_snd))))
  · exact a.val.continuous.comp cs

theorem padSide (p : Path x y) (a : GenLoop (Fin n) X x) (t : I) (u : Box n)
    (h : u ∈ Cube.boundary (Fin n)) : pad p a (t,u) = p t := by
  have he : 0 ≤ (t:ℝ)/4 := by linarith [t.2.1]
  simp [pad,rb h,he,val]
theorem padZero (p : Path x y) (a : GenLoop (Fin n) X x) (u : Box n) :
    pad p a (0,u) = a u := by
  unfold pad
  split_ifs with e
  · have b := onSide (u:=u) (t:=0) (by exact e)
    rw [initial] at b
    simp [rb b, left le_rfl, GenLoop.boundary a _ b]
  · exact congrArg a (initial u)
end Standard.Collar
