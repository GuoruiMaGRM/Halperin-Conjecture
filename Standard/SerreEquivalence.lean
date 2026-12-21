import Standard.SerreQuotient
noncomputable section
namespace Standard.SerreQuotient
open Coeff SerreEight R6.SerreSpaces
variable {B : TopCat.{0}} {b : B} {M D : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup D] [Module ℚ D] {i : ℕ} {T : System b M}

def forward (A : Identification T i D) : D ≃ₗ[ℚ] LocalH T i :=
  ((Submodule.quotEquivOfEq (cob T i) (LinearMap.ker A.send)
    (by ext a; exact (A.kernel a).symm.trans LinearMap.mem_ker.symm)).trans
    (A.send.quotKerEquivOfSurjective A.onto)).symm

theorem forwardClass (A : Identification T i D) (a : localCycles T i) :
    forward A (A.send a) = (cob T i).mkQ a :=
  (forward A).apply_symm_apply ((cob T i).mkQ a)

theorem putInjective (f : Fibration) (x : fibre f) (i n : ℕ) :
    Function.Injective (Vertex.put f.p x.val 2 i n) :=
  DirectSum.of_injective (β := fun d : ℕ × ℕ => Page f x d.1 d.2) (i,n)

/-- The older cocycle formulation implies the statement on quotients too. -/
theorem fromCycles (old : SerreEight.source) : source := by
  intro f x p r h
  obtain ⟨S,A,L⟩ := old f x p r h
  refine ⟨S,fun i q => forward (A i q),?_⟩
  intro i q j t u v
  obtain ⟨a,rfl⟩ := (A i q).onto u
  obtain ⟨d,rfl⟩ := (A j t).onto v
  let c := rep h S a d
  have hc : localCup (S t) a.val d.val c.val := (graph h S a d c).mpr (fun _ _ => rfl)
  have e : mul f x i q j t ((A i q).send a) ((A j t).send d) =
      (-1:ℚ)^(q*j) • (A (i+j) (q+t)).send c := by
    apply putInjective f x (i+j) ((i+j)+(q+t))
    rw [mul,putShift,map_smul]
    exact L i q j t a d c hc
  rw [e,map_smul,forwardClass,forwardClass,forwardClass,value h S a d c hc]

theorem equivalent : source ↔ SerreEight.source := ⟨toCycles,fromCycles⟩
end Standard.SerreQuotient
