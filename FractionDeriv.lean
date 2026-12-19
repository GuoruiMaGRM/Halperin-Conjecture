import Tame
noncomputable section
namespace R6.FractionDeriv
open TrivSqZeroExt KaehlerDifferential
variable {k V E K : Type} [Field k] [CommRing V] [Algebra k V]
  [CommRing E] [Algebra k E] [Field K] [Algebra V K]

-- Pull back a first-order perturbation along E -> K.
theorem pull (W : Submonoid V) [IsLocalization W K]
    (ρ : E →+* K) (base : ∀ r : k, ρ (algebraMap k E r) = algebraMap V K (algebraMap k V r))
    (d : Derivation k V V) :
    ∃ L : KaehlerDifferential k E →ₛₗ[ρ] K, ∀ x y, ρ x = algebraMap V K y →
      L (D k E x) = algebraMap V K (d y) := by
  let θ := algebraMap V K
  let F : V →+* TrivSqZeroExt K K :=
    { toFun := fun x => (θ x,θ (d x))
      map_zero' := TrivSqZeroExt.ext (map_zero θ) (by change θ (d 0) = 0; simp)
      map_one' := TrivSqZeroExt.ext (map_one θ) (by change θ (d 1) = 0; simp)
      map_add' := fun x y => TrivSqZeroExt.ext (map_add θ x y)
        (by change θ (d (x+y)) = θ (d x) + θ (d y); rw [map_add,map_add])
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul θ x y) (by
        rw [snd_mul,op_smul_eq_smul]
        change θ (d (x*y)) = θ x * θ (d y) + θ y * θ (d x)
        rw [d.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]) }
  have units : ∀ w : W, IsUnit (F w) := fun w =>
    isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units K w)
  let L : K →+* TrivSqZeroExt K K := IsLocalization.lift units
  have spec (y : V) : L (θ y) = F y := IsLocalization.lift_eq units y
  have fl (x : K) : (L x).fst = x := by
    obtain ⟨⟨a,w⟩,e⟩ := IsLocalization.surj W x
    change x * θ w.val = θ a at e
    apply (show IsUnit (θ w.val) from IsLocalization.map_units K w).mul_right_cancel
    have first (y : V) : (L (θ y)).fst = θ y := by rw [spec]; rfl
    calc
      _ = (L (x * θ w.val)).fst := by rw [map_mul,fst_mul,first]
      _ = _ := by rw [e,first]
  letI : Algebra E K := ρ.toAlgebra
  letI : Algebra k K := (ρ.comp (algebraMap k E)).toAlgebra
  letI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let δ := fun x : E => (L (ρ x)).snd
  have prod (x y : E) : δ (x*y) = x • δ y + y • δ x := by
    unfold δ
    rw [map_mul,map_mul,snd_mul,op_smul_eq_smul,fl,fl,Algebra.smul_def,Algebra.smul_def]
    rfl
  have constant (r : k) : δ (algebraMap k E r) = 0 := by
    unfold δ
    rw [base,spec]
    change θ (d (algebraMap k V r)) = 0
    rw [d.map_algebraMap,map_zero]
  let dl : E →ₗ[k] K :=
    { toFun := δ
      map_add' := by intros; unfold δ; rw [map_add,map_add,snd_add]
      map_smul' := by
        intro r x
        change δ (r • x) = r • δ x
        rw [Algebra.smul_def,prod,constant,smul_zero,add_zero,algebraMap_smul] }
  let D' := Derivation.mk' dl prod
  let liftD := D'.liftKaehlerDifferential
  let ψ : KaehlerDifferential k E →ₛₗ[ρ] K :=
    { toFun := liftD
      map_add' := map_add liftD
      map_smul' := by intro x y; rw [map_smul,Algebra.smul_def]; rfl }
  refine ⟨ψ,?_⟩
  intro x y e
  change D'.liftKaehlerDifferential (D k E x) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]
  change (L (ρ x)).snd = _
  rw [e,spec]
  rfl

omit [Field K] [Algebra V K] in
theorem coordinates {I : Type} [DecidableEq I] (b : Basis I V (KaehlerDifferential k V))
    (i j : I) (x : V) (hx : D k V x = b j) :
    (b.coord i).compDer (D k V) x = if j = i then 1 else 0 := by
  change b.coord i (D k V x) = _
  rw [hx,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
end R6.FractionDeriv
