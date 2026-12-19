import ConstantCochains
namespace R6.ConstantCohomology
open TensorProduct ConstantCochains
noncomputable section
variable {k V I R S T : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype I]
    {e : Basis I k V}

def boundaries {W : Type} [AddCommGroup W] [Module k W]
    (a : (R → W) →ₗ[k] (S → W)) (b : (S → W) →ₗ[k] (T → W)) :
    Submodule k (LinearMap.ker b) :=
  (LinearMap.range a).comap (LinearMap.ker b).subtype

abbrev H {W : Type} [AddCommGroup W] [Module k W]
    (a : (R → W) →ₗ[k] (S → W)) (b : (S → W) →ₗ[k] (T → W)) :=
  (LinearMap.ker b) ⧸ boundaries a b

variable {a : (R → k) →ₗ[k] (S → k)} {b : (S → k) →ₗ[k] (T → k)}
    {A : (R → V) →ₗ[k] (S → V)} {B : (S → V) →ₗ[k] (T → V)}

theorem complex (ha : Compatible e a A) (hb : Compatible e b B)
    (sq : ∀ x, b (a x) = 0) (x) : B (A x) = 0 := by
  apply (unpack e T).injective
  funext i
  rw [hb,ha,sq,map_zero]
  rfl

def coords (hb : Compatible e b B) (i : I) : LinearMap.ker B →ₗ[k] LinearMap.ker b where
  toFun z := ⟨unpack e S z.val i,by
    rw [LinearMap.mem_ker,← hb,LinearMap.mem_ker.mp z.property,map_zero]
    rfl⟩
  map_add' := by intro x y; apply Subtype.ext; simp
  map_smul' := by intro r x; apply Subtype.ext; simp

def classes (a : (R → k) →ₗ[k] (S → k)) (hb : Compatible e b B) :
    LinearMap.ker B →ₗ[k] (I → H a b) :=
  LinearMap.pi fun i => (boundaries a b).mkQ.comp (coords hb i)

theorem surj (a : (R → k) →ₗ[k] (S → k)) (hb : Compatible e b B) :
    Function.Surjective (classes a hb) := by
  intro y
  choose z hz using fun i => (boundaries a b).mkQ_surjective (y i)
  let x := (unpack e S).symm (fun i => (z i).val)
  have ex : unpack e S x = fun i => (z i).val := (unpack e S).apply_symm_apply _
  have hx : x ∈ LinearMap.ker B := by
    apply LinearMap.mem_ker.mpr
    apply (unpack e T).injective
    funext i
    rw [hb,ex,map_zero]
    exact (z i).property
  refine ⟨⟨x,hx⟩,?_⟩
  funext i
  have eq : coords hb i ⟨x,hx⟩ = z i := Subtype.ext (congrFun ex i)
  exact (congrArg (boundaries a b).mkQ eq).trans (hz i)

theorem ker (ha : Compatible e a A) (hb : Compatible e b B) :
    LinearMap.ker (classes a hb) = boundaries A B := by
  ext z
  have iff (i) : classes a hb z i = 0 ↔ ∃ x, a x = unpack e S z.val i :=
    by
      change (boundaries a b).mkQ (coords hb i z) = 0 ↔ _
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,boundaries,Submodule.mem_comap,LinearMap.mem_range]
      rfl
  unfold boundaries
  rw [LinearMap.mem_ker,Submodule.mem_comap,LinearMap.mem_range]
  constructor
  · intro h
    choose x hx using fun i => (iff i).mp (congrFun h i)
    refine ⟨(unpack e R).symm x,(unpack e S).injective ?_⟩
    funext i
    rw [ha,LinearEquiv.apply_symm_apply,hx]
    rfl
  · rintro ⟨x,hx⟩
    funext i
    exact (iff i).mpr ⟨unpack e R x i,by rw [← ha,hx]; rfl⟩

def compare [DecidableEq I] (ha : Compatible e a A) (hb : Compatible e b B) :
    H A B ≃ₗ[k] H a b ⊗[k] V :=
  ((Submodule.quotEquivOfEq _ _ (ker ha hb).symm).trans
    ((classes a hb).quotKerEquivOfSurjective (surj a hb))).trans
      (components e (H a b)).symm
end
end R6.ConstantCohomology
