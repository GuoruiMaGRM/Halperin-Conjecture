import Standard.VertexChains

noncomputable section
namespace Standard
namespace Based
open CategoryTheory

/-- Every local system admits a trivialization. This formulation works
simultaneously for all coefficient groups and all transport actions. -/
def ConstantSystems (B : TopCat.{0}) : Prop :=
  ∀ (M : FundamentalGroupoid B → Type)
    (T : ∀ {a b : FundamentalGroupoid B}, (a ⟶ b) → (M a ≃ M b)),
    (∀ a, T (𝟙 a) = Equiv.refl _) →
    (∀ a b c (p : a ⟶ b) (q : b ⟶ c), T (p ≫ q) = (T p).trans (T q)) →
    ∀ o, ∃ e : ∀ a, M a ≃ M o,
      e o = Equiv.refl _ ∧ (∀ a b (p : a ⟶ b), (T p).trans (e b) = e a) ∧
      ∀ a, ∃ p : a ⟶ o, e a = T p

theorem trivialize (B : TopCat.{0}) (hb : SimplyConnectedSpace B) : ConstantSystems B := by
  intro M T idT compT o
  have pair := simply_connected_iff_paths_homotopic.mp hb
  have reach (a : FundamentalGroupoid B) : Nonempty (a ⟶ o) := by
    obtain ⟨p⟩ := pair.1.joined a.as o.as
    exact ⟨⟦p⟧⟩
  let p := fun a => Classical.choice (reach a)
  have eq {a b : FundamentalGroupoid B} (u v : a ⟶ b) : u = v :=
    @Subsingleton.elim _ (pair.2 a.as b.as) u v
  refine ⟨fun a => T (p a),?_,?_,fun a => ⟨p a,rfl⟩⟩
  · change T (p o) = _
    rw [eq (p o) (𝟙 o),idT]
  · intro a b q
    rw [← compT,eq (q ≫ p b) (p a)]

open Filtration
variable {X : TopCat.{0}} {n m : ℕ} {x : X}

theorem cup_agree {a c : Raw X m} {b d : Raw X n}
    (h : ∀ u, based x u → a u = c u) (k : ∀ u, based x u → b u = d u)
    (u : Cube X (m+n)) (hu : based x u) : cup a b u = cup c d u := by
  unfold cup
  apply Finset.sum_congr rfl
  intro s _
  split_ifs with hs ht
  · rw [h _ (sideBased hs hu (.inl rfl)),k _ (sideBased ht hu (.inr rfl))]
  all_goals rfl

theorem delta_agree {a b : Raw X n} (h : ∀ u, based x u → a u = b u)
    (u : Cube X (n+1)) (hu : based x u) : delta X n a u = delta X n b u := by
  simp only [delta,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [h _ (basedFace hu i (.inr rfl)),h _ (basedFace hu i (.inl rfl))]

/-- No relations among distinct nondegenerate evaluations. -/
theorem independent : LinearIndependent ℚ
    (fun u : {u : Cube X n // ¬ degenerate u} => ev u.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s a e i hi
  let z : normalized X n := ⟨fun v => if v = i.val then 1 else 0,
    fun v hv => if_neg (show v ≠ i.val from fun h => i.property (h ▸ hv))⟩
  have t := DFunLike.congr_fun e z
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem i hi] at t
  · simpa [LinearMap.smul_apply,ev,z] using t
  · intro j _ ne
    have neq : j.val ≠ i.val := fun h => ne (Subtype.ext h)
    simp [LinearMap.smul_apply,ev,z,neq]

theorem boundary_squared (c : Ambient X (n+2)) : bd X n (bd X (n+1) c) = 0 := by
  apply LinearMap.ext
  intro z
  change c (D X (n+1) (D X n z)) = 0
  rw [show D X (n+1) (D X n z) = 0 from Subtype.ext (deltaSquared z.val),map_zero]

theorem preserves (x : X) (n : ℕ) : (atC x (n+1)).map (bd X n) ≤ atC x n := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  exact faces u (fun i _ h => basedFace hu i h)
end Based
end Standard
