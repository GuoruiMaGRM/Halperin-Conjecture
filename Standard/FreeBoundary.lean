import Standard.FreeCubes
noncomputable section
namespace Standard.FreeCubes
open Based Filtration
variable {X B : TopCat.{0}} {n : ℕ}
def facesSum (u : Cube X (n+1)) : Cb X n :=
  ∑ i : Fin (n+1), (-1:ℚ)^i.val • (cube (u.comp (face i 1)) - cube (u.comp (face i 0)))
theorem facesEval (u : Cube X (n+1)) :
    realize X n (facesSum u) = bd X n (ev u) := by
  simp only [facesSum,map_sum,map_smul,map_sub,realizeCube]
  apply LinearMap.ext
  intro z
  change _ = delta X n z.val u
  simp only [delta,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,ev]
def boundary (X : TopCat.{0}) (n : ℕ) : Cb X (n+1) →ₗ[ℚ] Cb X n := by
  refine (deg X (n+1)).liftQ (Finsupp.linearCombination ℚ facesSum) (Submodule.span_le.mpr ?_)
  rintro _ ⟨u,hu,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,onGen]
  apply inject X n
  rw [facesEval,← realizeCube,kill u hu,map_zero,map_zero,map_zero]
theorem onCube (u : Cube X (n+1)) : boundary X n (cube u) = facesSum u := onGen _ _
theorem chain (c : Cb X (n+1)) :
    realize X n (boundary X n c) = bd X n (realize X (n+1) c) := by
  have eq : (realize X n).comp ((boundary X n).comp (deg X (n+1)).mkQ) =
      (bd X n).comp ((realize X (n+1)).comp (deg X (n+1)).mkQ) := by
    apply freeExt
    intro u
    change realize X n (boundary X n (cube u)) = bd X n (realize X (n+1) (cube u))
    rw [onCube,facesEval,realizeCube]
  obtain ⟨v,rfl⟩ := (deg X (n+1)).mkQ_surjective c
  exact DFunLike.congr_fun eq v
theorem square (c : Cb X (n+2)) : boundary X n (boundary X (n+1) c) = 0 := by
  apply inject X n
  rw [chain,chain,boundary_squared,map_zero]
def closed (X : TopCat.{0}) : (n : ℕ) → Submodule ℚ (Cb X n)
  | 0 => ⊤
  | n+1 => LinearMap.ker (boundary X n)
theorem cyclesEq (c : Cb X n) :
    realize X n c ∈ closedChain X n ↔ c ∈ closed X n := by
  cases n with
  | zero => simp [closedChain,closed]
  | succ n =>
    rw [closed,closedChain,LinearMap.mem_ker,LinearMap.mem_ker,← chain]
    exact (inject X n).eq_iff' (map_zero _)
theorem bounds (P : Cube X (n+1) → Prop) (c : Cb X n) :
    realize X n c ∈ (chains P).map (bd X n) ↔ c ∈ (sub P).map (boundary X n) := by
  rw [← image]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,e⟩
    exact ⟨v,hv,inject X n ((chain v).trans e)⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,(chain v).symm⟩
theorem allBounds (c : Cb X n) :
    realize X n c ∈ (allC X (n+1)).map (bd X n) ↔ c ∈ LinearMap.range (boundary X n) := by
  simpa only [full,Submodule.map_top] using bounds (fun _ => True) c

/-- Serre II §3 p.444. Surjectivity and injectivity on homology, written
in the free rational cube complex modulo the degenerate generators. -/
def fixedVertices : Prop :=
  ∀ (X : TopCat.{0}) (x : X), PathConnectedSpace X → ∀ n,
    (∀ c ∈ closed X n, ∃ b ∈ sub (based x), b ∈ closed X n ∧
      c-b ∈ LinearMap.range (boundary X n)) ∧
    (∀ b ∈ sub (n:=n) (based x), b ∈ LinearMap.range (boundary X n) →
      b ∈ (sub (based x)).map (boundary X n))

theorem transport (h : fixedVertices) : Based.Homology := by
  intro X x conn n
  obtain ⟨a,b⟩ := h X x conn n
  constructor
  · intro c hc hz
    rw [← range] at hc
    obtain ⟨v,rfl⟩ := hc
    obtain ⟨w,hw,hwz,e⟩ := a v ((cyclesEq v).mp hz)
    exact ⟨_,(incl x w).mpr hw,(cyclesEq w).mpr hwz,by rw [← map_sub];exact (allBounds _).mpr e⟩
  · intro w hw he
    unfold atC at hw
    rw [← image] at hw
    obtain ⟨v,hv,rfl⟩ := hw
    exact (bounds (based x) v).mpr (b v hv ((allBounds v).mp he))
end Standard.FreeCubes
