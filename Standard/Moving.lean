import Standard.Collar
noncomputable section
namespace Standard.Collar
local notation "I" => unitInterval
variable {n : ℕ} [NeZero n] {X : TopCat.{0}} {x y : X}
  (p : Path x y) (a b : GenLoop (Fin n) X x)
def finish : GenLoop (Fin n) X y :=
  ⟨⟨fun u => pad p a (1,u),(cp p a).comp (continuous_const.prodMk continuous_id)⟩,
    fun u hu => (padSide p a 1 u hu).trans p.target⟩

theorem congr (h : GenLoop.Homotopic a b) :
    GenLoop.Homotopic (finish p a) (finish p b) := by
  obtain ⟨H⟩ := h
  let F (z : I × Box n) :=
    if rad z.2 ≤ (1:ℝ)/4 then p (clamp (1-4*rad z.2))
    else H (z.1,stretch 1 z.2)
  have c : Continuous F := by
    apply Continuous.if_le _ _ (cr.comp continuous_snd) continuous_const
    · intro z e
      change rad z.2 = (1:ℝ)/4 at e
      rw [left (by linarith : 1-4*rad z.2 ≤ 0),p.source,
        H.eq_fst _ (onSide (t:=1) e.le),a.property _ (onSide (t:=1) e.le)]
    · exact p.continuous.comp (cc.comp (continuous_const.sub
        (continuous_const.mul (cr.comp continuous_snd))))
    · exact H.continuous.comp (continuous_fst.prodMk
        (cs.comp (continuous_const.prodMk continuous_snd)))
  refine ⟨{toFun := F, continuous_toFun := c, map_zero_left := ?_, map_one_left := ?_, prop' := ?_}⟩
  · intro u
    change F (0,u) = pad p a (1,u)
    simp [F,pad]
    rfl
  · intro u
    change F (1,u) = pad p b (1,u)
    simp [F,pad]
    rfl
  · intro t u hu
    change F (t,u) = pad p a (1,u)
    simp [F,pad,rb hu]

omit [NeZero n] in
structure Moves (p : Path x y) (a : GenLoop (Fin n) X x) (d : GenLoop (Fin n) X y) where
  F : C(I × Box n,X)
  start : ∀ u, F (0,u) = a u
  stop : ∀ u, F (1,u) = d u
  side : ∀ t u, u ∈ Cube.boundary (Fin n) → F (t,u) = p t

def motion : Moves p a (finish p a) :=
  ⟨⟨pad p a,cp p a⟩,padZero p a,fun _ => rfl,padSide p a⟩

variable {p a b} {d e : GenLoop (Fin n) X y}
def Moves.reverse (m : Moves p a d) : Moves p.symm d a where
  F := ⟨fun z => m.F (unitInterval.symm z.1,z.2),
    m.F.continuous.comp (by fun_prop)⟩
  start u := by simpa using m.stop u
  stop u := by simpa using m.start u
  side t u h := m.side _ u h

theorem Moves.endpoints (m : Moves p a d) : GenLoop.Homotopic d (finish p a) := by
  let G (z : I × Box n) :=
    m.F (clamp (max (1-(z.1:ℝ)) (1-4*rad z.2)),stretch z.1 z.2)
  have c : Continuous G := m.F.continuous.comp ((cc.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
     (continuous_const.sub (continuous_const.mul (cr.comp continuous_snd))))).prodMk cs)
  refine ⟨{toFun := G, continuous_toFun := c, map_zero_left := ?_, map_one_left := ?_, prop' := ?_}⟩
  · intro u
    change G (0,u) = d u
    have eq : max (1-((0:I):ℝ)) (1-4*rad u) = 1 := by
      simp only [show ((0:I):ℝ) = 0 from rfl,sub_zero]
      exact max_eq_left (by linarith [nonneg u])
    dsimp only [G]
    rw [eq,right le_rfl,initial,m.stop]
  · intro u
    change G (1,u) = pad p a (1,u)
    change m.F (clamp (max (1-1) (1-4*rad u)),stretch 1 u) =
      if rad u ≤ (1:ℝ)/4 then p (clamp (1-4*rad u)) else a (stretch 1 u)
    split_ifs with h
    · rw [max_eq_right (by linarith : 1-(1:ℝ) ≤ 1-4*rad u),m.side _ _ (onSide (t:=1) h)]
    · rw [left (by simp only [max_le_iff];constructor <;> linarith :
        max (1-(1:ℝ)) (1-4*rad u) ≤ 0),m.start]
  · intro t u hu
    change G (t,u) = d.val u
    have eq : max (1-(t:ℝ)) (1-4*rad u) = 1 := by
      rw [rb hu,mul_zero,sub_zero,max_eq_right (by linarith [t.2.1])]
    dsimp only [G]
    rw [eq,right le_rfl,m.side _ _ (onSide (by rw [rb hu];linarith [t.2.1])),p.target,d.property _ hu]
end Standard.Collar
