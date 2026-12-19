import KoszulExact
import Terminal
namespace R6.CoordinateSequence
open MvPolynomial Cancellation
noncomputable section
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k

theorem next (P : List σ) (i : σ) (hi : i ∉ P) :
    Reg (Ideal.ofList (P.map X)) (X i : S) := by
  classical
  let J : Ideal S := Ideal.ofList (P.map X)
  let v (j : σ) : S := if j ∈ P then 0 else X j
  let g : S →+* S := eval₂Hom C v
  have e (j : σ) : g (X j) = v j := eval₂Hom_X' _ _ _
  have sub : J ≤ RingHom.ker g := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact RingHom.mem_ker.mpr ((e j).trans (if_pos hj))
  let q := Ideal.Quotient.mk J
  have eq : q.comp g = q := by
    apply ringHom_ext
    · intro c
      exact congrArg q (eval₂Hom_C C v c)
    · intro j
      rw [RingHom.comp_apply,e]
      by_cases hj : j ∈ P
      · rw [show v j = 0 from if_pos hj,map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr
          (show X j ∈ J from Ideal.subset_span (List.mem_map.mpr ⟨j,hj,rfl⟩))).symm
      · rw [show v j = X j from if_neg hj]
  intro x hx
  have h := RingHom.mem_ker.mp (sub hx)
  rw [map_mul,e,show v i = X i from if_neg hi] at h
  have z := (mul_eq_zero.mp h).resolve_left (X_ne_zero i)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  rw [← eq,RingHom.comp_apply,z,map_zero]

theorem tail (P l : List σ) (hd : (P ++ l).Nodup) :
    Sequence.Seq (Ideal.ofList (P.map (X : σ → S))) (l.map X) := by
  induction l generalizing P with
  | nil => trivial
  | cons i l ih =>
    constructor
    · exact next P i (fun h => (List.nodup_append.mp hd).2.2 h List.mem_cons_self)
    · have h := ih (P ++ [i]) (by simpa using hd)
      rw [List.map_append,Ideal.ofList_append,List.map_singleton,Ideal.ofList_singleton] at h
      exact h

theorem cancel [Fintype σ] (O : List σ) (hd : O.Nodup) (a : S) (l : List S)
    (len : O.length = l.length+1)
    (nil : ∀ i : σ, X i ∈ (Ideal.ofList (a::l)).radical) :
    Reg (Ideal.ofList l) a := by
  classical
  have powers : ∀ i : σ, ∃ n : ℕ, (X i)^n ∈ Ideal.ofList (a::l) := nil
  choose n hn using powers
  let q := Finset.univ.sup n
  have seq : Sequence.Seq ⊥ (O.map (X : σ → S)) := by
    simpa using tail (k:=k) [] O (by simpa using hd)
  refine KoszulExact.criterion a l _ (Sequence.powers seq q) ?_ (by simpa using len)
  intro b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact (Ideal.ofList (a::l)).pow_mem_of_pow_mem (hn i) (Finset.le_sup (Finset.mem_univ i))
end
end R6.CoordinateSequence
