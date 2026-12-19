import Standard.ClassicalInputs
noncomputable section
namespace Standard
namespace Vertex
open Filtration
variable {X B : TopCat.{0}} (p : C(X,B)) (x : X) (r i n : ℕ)

abbrev Co (x : X) (n : ℕ) := {u : Cube X n // based x u} → ℚ

def res : Raw X n →ₗ[ℚ] Co x n where
  toFun a u := a u.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def ext : Co x n →ₗ[ℚ] Raw X n := by
  classical
  exact { toFun := fun a u => if hu : based x u then a ⟨u,hu⟩ else 0
          map_add' := by intros; funext u; split_ifs <;> simp_all
          map_smul' := by intros; funext u; split_ifs <;> simp_all }

theorem sectionRes (a : Co x n) : res x n (ext x n a) = a := by
  funext u
  simp [res,ext,u.property]

theorem invisible {a : Raw X n} (ha : res x n a = 0) (j : ℤ) : a ∈ F p x j n :=
  fun u hu _ => congrFun ha ⟨u,hu⟩

theorem invisibleCycle {a : Raw X n} (ha : res x n a = 0) : a ∈ Z p x r i n :=
  ⟨invisible p x n ha _,stable (invisible p x n ha _)⟩

def cyclesV := (Z p x r i n).map (res x n)
def relV := ((N p x r i n).map (res x n)).comap (cyclesV p x r i n).subtype
abbrev page := cyclesV p x r i n ⧸ relV p x r i n

def restrictZ : Z p x r i n →ₗ[ℚ] cyclesV p x r i n :=
  ((res x n).comp (Z p x r i n).subtype).codRestrict _ (fun z => ⟨_,z.property,rfl⟩)

def restrictE : E p x r i n →ₗ[ℚ] page p x r i n :=
  (relations p x r i n).mapQ _ (restrictZ p x r i n) (fun z hz => ⟨z.val,hz,rfl⟩)

theorem faithful : Function.Injective (restrictE p x r i n) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨z,rfl⟩ := (relations p x r i n).mkQ_surjective v
  have hz : restrictZ p x r i n z ∈ relV p x r i n :=
    (Submodule.Quotient.mk_eq_zero _).mp hv
  obtain ⟨u,hu,e⟩ := hz
  change res x n u = res x n z.val at e
  apply (exactClass p x z).mpr
  have he : res x n (z.val-u) = 0 := by rw [map_sub,e,sub_self]
  simpa using (N p x r i n).add_mem (low (invisible p x n he _)) hu

theorem onto : Function.Surjective (restrictE p x r i n) := by
  intro v
  obtain ⟨z,rfl⟩ := (relV p x r i n).mkQ_surjective v
  obtain ⟨u,hu,e⟩ := z.property
  refine ⟨q p x _ _ _ ⟨u,hu⟩,?_⟩
  exact congrArg (relV p x r i n).mkQ (show restrictZ p x r i n ⟨u,hu⟩ = z from Subtype.ext e)

def iso : E p x r i n ≃ₗ[ℚ] page p x r i n :=
  LinearEquiv.ofBijective _ ⟨faithful p x r i n,onto p x r i n⟩

theorem agree (a b : Z p x r i n) (he : ∀ u, based x u → a.val u = b.val u) :
    q p x r i n a = q p x r i n b := by
  rw [← sub_eq_zero,← map_sub]
  apply (exactClass p x _).mpr
  apply low
  intro u hu _
  exact sub_eq_zero.mpr (he u hu)

theorem intrinsic (a : Co x n) :
    a ∈ cyclesV p x r i n ↔ ext x n a ∈ Z p x r i n := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    have hz : res x n (ext x n (res x n u)-u) = 0 := by rw [map_sub,sectionRes,sub_self]
    simpa using (Z p x r i n).add_mem (invisibleCycle p x r i n hz) hu
  · exact fun h => ⟨_,h,sectionRes x n a⟩
end Vertex
end Standard
