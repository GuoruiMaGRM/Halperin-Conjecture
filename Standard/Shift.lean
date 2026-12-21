import Standard.Cup
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
noncomputable section
namespace Standard.Shift
open DirectSum
variable (V : ℕ → ℕ → Type) [∀ i n, AddCommGroup (V i n)] [∀ i n, Module ℚ (V i n)]
abbrev Tot := DirectSum (ℕ × ℕ) fun d => V d.1 d.2
abbrev Quad := DirectSum (ℕ × ℕ) fun d => V d.1 (d.1+d.2)
def incT (i n : ℕ) : V i n →ₗ[ℚ] Tot V :=
  lof ℚ (ℕ × ℕ) (fun d => V d.1 d.2) (i,n)
def incQ (i q : ℕ) : V i (i+q) →ₗ[ℚ] Quad V :=
  lof ℚ (ℕ × ℕ) (fun d => V d.1 (d.1+d.2)) (i,q)
def forward : Quad V →ₗ[ℚ] Tot V :=
  toModule ℚ (ℕ × ℕ) (Tot V) (fun d => incT V d.1 (d.1+d.2))
def transport (i n q : ℕ) (e : i+q=n) : V i n →ₗ[ℚ] Quad V := e ▸ incQ V i q
def fromT (i n : ℕ) : V i n →ₗ[ℚ] Quad V :=
  if h : i ≤ n then transport V i n (n-i) (Nat.add_sub_of_le h) else 0
def backward : Tot V →ₗ[ℚ] Quad V :=
  toModule ℚ (ℕ × ℕ) (Quad V) (fun d => fromT V d.1 d.2)
theorem compute (i q : ℕ) (a : V i (i+q)) :
    forward V (incQ V i q a) = incT V i (i+q) a := by
  unfold forward incQ
  rw [toModule_lof]
theorem reverse (i q : ℕ) (a : V i (i+q)) :
    backward V (incT V i (i+q) a) = incQ V i q a := by
  unfold backward incT
  rw [toModule_lof]
  change fromT V i (i+q) a = _
  simp [fromT,Nat.add_sub_cancel_left]
  rfl
theorem inject : Function.Injective (forward V) := by
  apply Function.LeftInverse.injective (g:=backward V)
  intro a
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | of d a =>
    obtain ⟨i,q⟩ := d
    change backward V (forward V (incQ V i q a)) = incQ V i q a
    rw [compute,reverse]
theorem onto (h : ∀ i n, n < i → ∀ a : V i n, a = 0) :
    Function.Surjective (forward V) := by
  intro a
  refine ⟨backward V a,?_⟩
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | of d a =>
    obtain ⟨i,n⟩ := d
    change forward V (backward V (incT V i n a)) = incT V i n a
    by_cases hi : i ≤ n
    · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [reverse,compute]
    · rw [h i n (by omega) a];simp
def equiv (h : ∀ i n, n < i → ∀ a : V i n, a = 0) : Quad V ≃ₗ[ℚ] Tot V :=
  LinearEquiv.ofBijective _ ⟨inject V,onto V h⟩
end Standard.Shift
