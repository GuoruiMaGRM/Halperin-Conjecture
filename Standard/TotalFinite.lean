import Standard.Cup
noncomputable section
namespace Standard
open DirectSum
theorem finiteDirect (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)] :
    Module.Finite ℚ (DirectSum ℕ V) ↔ finiteFamily V := by
  classical
  constructor
  · intro hf
    constructor
    · intro n
      exact Module.Finite.of_injective (lof ℚ ℕ V n)
        (Function.LeftInverse.injective (g := component ℚ ℕ V n) (component.lof_self ℚ n))
    obtain ⟨s,h⟩ := Module.finite_def.mp hf
    let bound (v : DirectSum ℕ V) := v.support.sup id
    refine ⟨s.sup bound + 1,fun n hn => ?_⟩
    have all (v : DirectSum ℕ V) : component ℚ ℕ V n v = 0 := by
      have mem : v ∈ Submodule.span ℚ (↑s : Set (DirectSum ℕ V)) := by rw [h];trivial
      apply Submodule.span_induction (p := fun w _ => component ℚ ℕ V n w = 0) _ _ _ _ mem
      · intro w hw
        change w n = 0
        by_contra e
        have ll : n ≤ bound w := Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr e)
        exact (Nat.not_lt_of_ge (ll.trans (Finset.le_sup (f := bound) hw))) hn
      · exact map_zero _
      · intro a b _ _ ha hb
        rw [map_add,ha,hb,zero_add]
      · intro c a _ ha
        rw [map_smul,ha,smul_zero]
    exact ⟨fun a b => by simpa using (all (lof ℚ ℕ V n a)).trans (all (lof ℚ ℕ V n b)).symm⟩
  · rintro ⟨hf,N,hN⟩
    letI : ∀ i : Fin N, Module.Finite ℚ (V i.val) := fun i => hf _
    let L : DirectSum ℕ V →ₗ[ℚ] ((i : Fin N) → V i.val) :=
      LinearMap.pi (fun i => component ℚ ℕ V i.val)
    apply Module.Finite.of_injective L
    intro a b h
    apply DirectSum.ext_component ℚ
    intro n
    by_cases hn : n < N
    · exact congrFun h ⟨n,hn⟩
    · letI := hN n (le_of_not_gt hn)
      exact Subsingleton.elim _ _
end Standard
