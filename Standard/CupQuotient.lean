import Standard.VectorDescent
import Standard.LocalQuotient
noncomputable section
namespace Standard.VectorCup
open Coeff Filtration Based
variable {X : TopCat.{0}} {x : X} {m n : ℕ}
variable {U V W : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- Two presentations will be used, one for scalar cochains on the fibre
and one for the local system over a simply connected base. -/
structure Model (x : X) (U : Type) [AddCommGroup U] [Module ℚ U] (m : ℕ) where
  Z : Submodule ℚ (Cube X m → U)
  R : Submodule ℚ Z
  cycle : ∀ a, a ∈ Z ↔ normed a ∧ zeroOn x (differential U m a)
  bound : ∀ a : Z, a ∈ R ↔ exactV x U m a.val

def scalar (x : X) (m : ℕ) : Model x ℚ m where
  Z := ZV x m
  R := RV x m
  cycle _ := Iff.rfl
  bound := scalarExact x m

def system (h : SimplyConnectedSpace X) (T : System x U) (m : ℕ) : Model x U m where
  Z := localCycles T m
  R := cob T m
  cycle a := by
    change (normed a ∧ ∀ u (hu : based x u), twist T m a u hu = 0) ↔ _
    simp only [untwist T _ h,zeroOn]
  bound a := exactIff T m h a.val

variable (P : U →ₗ[ℚ] V →ₗ[ℚ] W)
  (A : Model x U m) (D : Model x V n) (C : Model x W (m+n))
def pair (a : A.Z) (b : D.Z) : C.Z :=
  ⟨star P a.val b.val,(C.cycle _).mpr
    ⟨normal P ((A.cycle _).mp a.property).1 ((D.cycle _).mp b.property).1,
      closed P ((A.cycle _).mp a.property).2 ((D.cycle _).mp b.property).2⟩⟩

def raw : A.Z →ₗ[ℚ] D.Z →ₗ[ℚ] (C.Z ⧸ C.R) :=
  LinearMap.mk₂ ℚ (fun a b => C.R.mkQ (pair P A D C a b))
    (fun a c b => by
      rw [← map_add]
      apply congrArg _
      apply Subtype.ext
      funext u
      simp only [pair,Submodule.coe_add,Pi.add_apply,star,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      unfold term ev
      split_ifs <;> simp [map_add,smul_add])
    (fun r a b => by
      rw [← map_smul]
      apply congrArg _
      apply Subtype.ext
      funext u
      simp only [pair,Submodule.coe_smul,Pi.smul_apply,star,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      unfold term ev
      split_ifs <;> simp [map_smul,smul_comm r])
    (fun a b d => by
      rw [← map_add]
      apply congrArg _
      apply Subtype.ext
      funext u
      simp only [pair,Submodule.coe_add,Pi.add_apply,star,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      unfold term ev
      split_ifs <;> simp [map_add,smul_add])
    (fun r a b => by
      rw [← map_smul]
      apply congrArg _
      apply Subtype.ext
      funext u
      simp only [pair,Submodule.coe_smul,Pi.smul_apply,star,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s _
      unfold term ev
      split_ifs <;> simp [map_smul,smul_comm r])

def left := A.R.liftQ (raw P A D C) (by
  intro a ha
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro b
  apply (Submodule.Quotient.mk_eq_zero C.R).mpr
  apply (C.bound (pair P A D C a b)).mpr
  exact exactLeft P ((A.bound a).mp ha) ((D.cycle _).mp b.property).1
    ((D.cycle _).mp b.property).2 rfl)

def product : (A.Z ⧸ A.R) →ₗ[ℚ] (D.Z ⧸ D.R) →ₗ[ℚ] (C.Z ⧸ C.R) :=
  (D.R.liftQ (left P A D C).flip (by
    intro b hb
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    obtain ⟨a,rfl⟩ := A.R.mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero C.R).mpr
    apply (C.bound (pair P A D C a b)).mpr
    exact exactRight P ((A.cycle _).mp a.property).1 ((A.cycle _).mp a.property).2
      ((D.bound b).mp hb) rfl)).flip

theorem onClasses (a : A.Z) (b : D.Z) :
    product P A D C (A.R.mkQ a) (D.R.mkQ b) = C.R.mkQ (pair P A D C a b) := rfl
end Standard.VectorCup
