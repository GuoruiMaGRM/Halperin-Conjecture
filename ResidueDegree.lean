import RamificationRows
namespace R6.ResidueDegree
open IsLocalRing Polynomial
noncomputable section
variable {A V L F : Type} [CommRing A] [IsDomain A] [CommRing V] [IsDomain V]
    [IsLocalRing V] [Field L] [Field F] {e n : ℕ}

def DegreeBound {ρ : A →+* L} (inj : Function.Injective ρ) (e n : ℕ) : Prop :=
  letI : Algebra (FractionRing A) L := (IsFractionRing.lift (K:=FractionRing A) inj).toAlgebra
  Module.Finite (FractionRing A) L ∧ e * Module.finrank (FractionRing A) L ≤ n

theorem finite [Algebra F L] (pos : 0 < e)
    (h : ∀ (I : Type) [Fintype I] (x : I → L), LinearIndependent F x → e*Fintype.card I ≤ n) :
    Module.Finite F L ∧ e * Module.finrank F L ≤ n := by
  let b := Module.Free.chooseBasis F L
  let T := Module.Free.ChooseBasisIndex F L
  have ft : Finite T := by
    by_contra bad
    letI : Infinite T := ⟨bad⟩
    have li := b.linearIndependent.comp (fun i : Fin (n+1) => Infinite.natEmbedding T i.val)
      ((Infinite.natEmbedding T).injective.comp Fin.val_injective)
    have t := h _ _ li
    rw [Fintype.card_fin] at t
    exact Nat.not_succ_le_self n ((Nat.le_mul_of_pos_left _ pos).trans t)
  letI : Fintype (Module.Free.ChooseBasisIndex F L) := Fintype.ofFinite T
  exact ⟨Module.Finite.of_basis b,by rw [Module.finrank_eq_card_basis b]; exact h _ _ b.linearIndependent⟩

theorem bound (ψ : A[X] →+* V) {ρ : A →+* ResidueField V} (inj : Function.Injective ρ)
    (hc : ∀ a, residue V (ψ (C a)) = ρ a) {π : V}
    (pos : 0 < e) (nx : ψ X ≠ 0) (gen : maximalIdeal V = Ideal.span {π})
    (div : π^e ∣ ψ X) (lim : BranchRank.Bound ψ n) : DegreeBound inj e n := by
  letI : Algebra (FractionRing A) (ResidueField V) :=
    (IsFractionRing.lift (K:=FractionRing A) inj).toAlgebra
  apply finite (F:=FractionRing A) (L:=ResidueField V) pos
  intro I fi x li
  choose y hy using fun i => residue_surjective (x i)
  have base : ∀ c : I → A, (∑ i, ρ (c i)*residue V (y i)) = 0 → ∀ i, c i = 0 := by
    intro c rel i
    have eq (a : A) : algebraMap (FractionRing A) (ResidueField V)
        (algebraMap A (FractionRing A) a) = ρ a := IsFractionRing.lift_algebraMap inj a
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_zero]
    apply Fintype.linearIndependent_iff.mp li (fun j => algebraMap A (FractionRing A) (c j)) _ i
    simpa only [Algebra.smul_def,eq,hy] using rel
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    lim (Fin e × I) (fun t => π^t.1.val*y t.2)
      (RamificationRows.rows ψ ρ hc pos nx gen div y base)
end
end R6.ResidueDegree
