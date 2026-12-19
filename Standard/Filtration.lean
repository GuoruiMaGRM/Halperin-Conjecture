import Standard.Cubes
noncomputable section
namespace Standard
namespace Filtration
variable {X B : TopCat.{0}} (p : C(X,B)) (x : X)

def based {n : ℕ} (u : Cube X n) : Prop :=
  ∀ t : Box n, (∀ i, t i = 0 ∨ t i = 1) → u t = x

def first {n : ℕ} (u : Cube X n) (k : ℕ) : Prop :=
  ∀ s t : Box n, (∀ j : Fin n, j.val < k → s j = t j) → p (u s) = p (u t)

/-- Raw functions are extensions from the vertex-based cubes. All tests,
including normalization, are on these cubes. Values elsewhere disappear
in the page quotient. -/
def F (i : ℤ) (n : ℕ) : Submodule ℚ (Raw X n) where
  carrier := {z | ∀ u, based x u → (degenerate u ∨ ∃ k : ℕ, (k:ℤ) < i ∧ first p u k) → z u = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun {a b} ha hb u hu d => by simp [ha u hu d,hb u hu d]
  smul_mem' := fun c a ha u hu d => by simp [ha u hu d]

theorem decreasing {i j : ℤ} (h : i ≤ j) (n : ℕ) : F p x j n ≤ F p x i n := by
  intro a ha u hu hd
  apply ha u hu
  rcases hd with hd|⟨k,hk,e⟩
  · exact Or.inl hd
  · exact Or.inr ⟨k,lt_of_lt_of_le hk h,e⟩

theorem topDegree {i : ℤ} {n : ℕ} (h : (n:ℤ) < i) {z : Raw X n} (hz : z ∈ F p x i n)
    (u : Cube X n) (hu : based x u) : z u = 0 := by
  apply hz u hu
  right
  refine ⟨n,h,?_⟩
  intro s t e
  rw [show s = t from funext fun j => e j j.isLt]

def Z (r i : ℕ) (n : ℕ) := F p x i n ⊓ (F p x (i+r : ℕ) (n+1)).comap (delta X n)
def imageD (j : ℤ) : (n : ℕ) → Submodule ℚ (Raw X n)
  | 0 => ⊥
  | n+1 => (F p x j n).map (delta X n)

def N (r i n : ℕ) := F p x ((i:ℤ)+1) n ⊔ imageD p x ((i:ℤ)-r+1) n
def relations (r i n : ℕ) := (N p x r i n).comap (Z p x r i n).subtype
/-- E_r in column i and total degree n (second degree n-i). -/
abbrev E (r i n : ℕ) := Z p x r i n ⧸ relations p x r i n
def q (r i n : ℕ) := (relations p x r i n).mkQ

theorem exactClass {r i n : ℕ} (z : Z p x r i n) :
    q p x r i n z = 0 ↔ z.val ∈ N p x r i n :=
  Submodule.Quotient.mk_eq_zero _

theorem outside {r i n : ℕ} (h : n < i) : Subsingleton (E p x r i n) := by
  have a (v : E p x r i n) : v = 0 := by
    obtain ⟨z,rfl⟩ := (relations p x r i n).mkQ_surjective v
    apply (exactClass p x z).mpr
    unfold N
    apply le_sup_left (a := F p x ((i:ℤ)+1) n)
    intro u hu _
    exact topDegree p x (by exact_mod_cast h) z.property.1 u hu
  exact ⟨fun v w => (a v).trans (a w).symm⟩

/-- Both conditions are ordinary well-definedness, independent of collapse. -/
structure Laws : Prop where
  cycle : ∀ r i n, 2 ≤ r → ∀ z : Z p x r i n,
    delta X n z.val ∈ Z p x r (i+r) (n+1)
  boundary : ∀ r i n, 2 ≤ r → ∀ z : Z p x r i n, z.val ∈ N p x r i n →
    delta X n z.val ∈ N p x r (i+r) (n+1)

variable {p x}
def onCycles (L : Laws p x) (r i n : ℕ) (hr : 2 ≤ r) :
    Z p x r i n →ₗ[ℚ] Z p x r (i+r) (n+1) :=
  ((delta X n).comp (Z p x r i n).subtype).codRestrict _ (L.cycle r i n hr)

def d (L : Laws p x) (r i n : ℕ) (hr : 2 ≤ r) :
    E p x r i n →ₗ[ℚ] E p x r (i+r) (n+1) :=
  (relations p x r i n).mapQ _ (onCycles L r i n hr)
    (fun z hz => L.boundary r i n hr z hz)

def Collapse (p : C(X,B)) (x : X) : Prop :=
  ∀ r i n : ℕ, 2 ≤ r → ∀ z : Z p x r i n,
    delta X n z.val ∈ N p x r (i+r) (n+1)

theorem criterion (L : Laws p x) :
    Collapse p x ↔ ∀ r i n (hr : 2 ≤ r), d L r i n hr = 0 := by
  constructor
  · intro h r i n hr
    apply LinearMap.ext
    intro v
    obtain ⟨z,rfl⟩ := (relations p x r i n).mkQ_surjective v
    exact (exactClass p x (onCycles L r i n hr z)).mpr (h r i n hr z)
  · intro h r i n hr z
    apply (exactClass p x (onCycles L r i n hr z)).mp
    change d L r i n hr (q p x r i n z) = 0
    rw [h]
    rfl

theorem correction (r i n : ℕ) (z : Raw X n) :
    delta X n z ∈ N p x r (i+r) (n+1) ↔
      ∃ y ∈ F p x ((i:ℤ)+1) n, delta X n (z-y) ∈ F p x ((i:ℤ)+r+1) (n+1) := by
  unfold N
  rw [imageD,Nat.cast_add,add_sub_cancel_right]
  constructor
  · intro h
    obtain ⟨u,hu,_,⟨y,hy,rfl⟩,e⟩ := Submodule.mem_sup.mp h
    exact ⟨y,hy,by rw [map_sub,← e,add_sub_cancel_right]; exact hu⟩
  · rintro ⟨y,hy,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,⟨y,hy,rfl⟩,by rw [map_sub,sub_add_cancel]⟩
end Filtration
end Standard
