import Meier

namespace R6.FilteredEdge
open SerrePage
variable {k U W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] {P : (n : ℕ) → Page k n}
    {D : U →ₗ[k] W} {L : Submodule k U} {F : ℕ → Submodule k W}

/-- In degree b, L is filtration one and F n is filtration n+2 in degree b+1.
The target component of the page differential records the coboundary
modulo the next filtration and coboundaries of filtration one. -/
structure Comparison (P : (n : ℕ) → Page k n) (D : U →ₗ[k] W)
    (L : Submodule k U) (F : ℕ → Submodule k W) where
  readout : ∀ n, (P n).E →ₗ[k] (W ⧸ (F (n+1) ⊔ L.map D))
  computes : ∀ n x, D x ∈ F n → ∃ z, readout n ((P n).d z) =
    (F (n+1) ⊔ L.map D).mkQ (D x)

variable (C : Comparison P D L F) (zero : ∀ n, (P n).d = 0)
include C zero

theorem improve (n : ℕ) (x : U) (hx : D x ∈ F n) :
    ∃ y ∈ L, D (x-y) ∈ F (n+1) := by
  obtain ⟨z,hz⟩ := C.computes n x hx
  rw [zero,LinearMap.zero_apply,map_zero] at hz
  have h := (Submodule.Quotient.mk_eq_zero _).mp hz.symm
  obtain ⟨u,hu,v,⟨y,hy,rfl⟩,he⟩ := Submodule.mem_sup.mp h
  exact ⟨y,hy,by rw [map_sub,← he,add_sub_cancel_right]; exact hu⟩

theorem lift (bounded : ∃ N, F N = ⊥) (x : U) (hx : D x ∈ F 0) :
    ∃ z, x-z ∈ L ∧ D z = 0 := by
  have step (n : ℕ) : ∃ z, x-z ∈ L ∧ D z ∈ F n := by
    induction n with
    | zero => exact ⟨x,by simp,hx⟩
    | succ n ih =>
      obtain ⟨z,hz,h⟩ := ih
      obtain ⟨y,hy,he⟩ := improve C zero n z h
      exact ⟨z-y,by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact L.add_mem hz hy,he⟩
  obtain ⟨N,hN⟩ := bounded
  obtain ⟨z,hz,h⟩ := step N
  exact ⟨z,hz,by simpa [hN] using h⟩

theorem reaches {H A : Type} (edge : H → A) (a : A) (rep : U → Prop)
    (bounded : ∃ N, F N = ⊥) (start : ∃ x, rep x ∧ D x ∈ F 0)
    (stable : ∀ x z, rep x → x-z ∈ L → rep z)
    (closed : ∀ z, rep z → D z = 0 → a ∈ Set.range edge) :
    a ∈ Set.range edge := by
  obtain ⟨x,hx,h⟩ := start
  obtain ⟨z,hz,hc⟩ := lift C zero bounded x h
  exact closed z (stable x z hx hz) hc
end R6.FilteredEdge
