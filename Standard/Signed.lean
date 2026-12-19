import Standard.CohRing
namespace Standard
noncomputable section
open R6 R6.SerreSpaces R6.RationalProfile Filtration Ordinary
open scoped TensorProduct

variable {X : TopCat.{0}}
theorem evenOnly (A : Total X) (a : X) (P : Presentation (profile A a))
    (n : ℕ) (hn : ¬ Even n) (v : H X n) : v = 0 := by
  letI : CommRing A.A := commRing P
  have e : ∀ z : A.A, A.pr n z = 0 := by
    apply EvenFibre.evenInduction P.e P.graded P.ev
    · intro b c hb hc
      rw [map_add,hb,hc,zero_add]
    · intro m hm z hz
      change z ∈ A.G m at hz
      rw [A.natG] at hz
      obtain ⟨u,rfl⟩ := hz
      exact A.off _ _ (fun eq : n = m => hn (eq.symm ▸ hm)) _
  exact (A.left n v).symm.trans (e _)

namespace Signed
variable (h : Associative) (f : Fibration) (x : fibre f)
def component (i n : ℕ) :=
  Submodule.span ℚ {z : ((total h f.base).A ⊗[ℚ] (total h (fibre f)).A) | ∃ b : H f.base i, ∃ a ∈ (total h (fibre f)).G ((n:ℤ)-i), z = (total h f.base).inc i b ⊗ₜ[ℚ] a}

structure Comparison where
  e : sumPage f.p x.val 2 ≃ₗ[ℚ] ((total h f.base).A ⊗[ℚ] (total h (fibre f)).A)
  graded : ∀ i n, LinearMap.range (e.toLinearMap.comp (inc f.p x.val 2 i n)) = component h f i n
  product : ∀ i j m n a b,
    e (inc f.p x.val 2 (i+j) (m+n) (Filtration.mul f.p x.val 2 i j m n a b)) =
      (-1:ℚ)^((m-i)*j) • (e (inc f.p x.val 2 i m a) * e (inc f.p x.val 2 j n b))

def Serre (h : Associative) : Prop :=
  ∀ (f : Fibration) (x : fibre f), SimplyConnectedSpace f.base →
    SimplyConnectedSpace (fibre f) → finiteFamily (H (fibre f)) → Nonempty (Comparison h f x)

theorem noOdd (a : fibre f) (P : FPres (total h (fibre f)) a) (i m : ℕ) (ho : ¬ Even (m-i)) :
    component h f i m = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨b,z,hz,rfl⟩
  have he : i ≤ m := by
    by_contra hi
    exact ho (by rw [Nat.sub_eq_zero_of_le (by omega)]; exact Even.zero)
  rw [← Nat.cast_sub he,(total h (fibre f)).natG] at hz
  obtain ⟨v,rfl⟩ := hz
  rw [evenOnly (total h (fibre f)) a P _ ho v,map_zero,TensorProduct.tmul_zero]
  exact Submodule.zero_mem _

def unsigned (C : Comparison h f x) (a : fibre f) (P : FPres (total h (fibre f)) a) :
    E2Data f x (total h f.base) (total h (fibre f)) a P := by
  letI : CommRing (total h (fibre f)).A := commRing P
  refine ⟨C.e,C.graded,?_⟩
  intro i j m n u v
  rw [C.product]
  by_cases he : Even (m-i)
  · rw [(he.mul_right j).neg_one_pow,one_smul]
  · have hz : C.e (inc f.p x.val 2 i m u) ∈ component h f i m := by
      rw [← C.graded]
      exact ⟨u,rfl⟩
    rw [noOdd h f a P i m he,Submodule.mem_bot] at hz
    rw [hz,zero_mul,smul_zero]

end Signed
end
end Standard
