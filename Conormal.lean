import LocalDifferential
noncomputable section
namespace R6.Conormal
open MvPolynomial PowerTransfer ReducedRow KaehlerDifferential
variable {k E σ T : Type} [Field k] [CommRing E] [Algebra k E] [CommRing T]
local notation "S" => MvPolynomial σ k

def vector (π : S →+* E) (f : S) : σ → E := fun i => π (pderiv i f)

omit [Algebra k E] in
theorem generate (π : S →+* E) (H : Set S) (a : S)
    (kill : ∀ f ∈ Ideal.span H, π f = 0) :
    let M := Submodule.span E (Set.range fun z : ↥(insert a H) => vector π z.val)
    ∀ x ∈ Ideal.span H, vector π x ∈ M := by
  intro M x hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    exact Submodule.subset_span ⟨⟨z,Set.mem_insert_of_mem _ hz⟩,rfl⟩
  | zero =>
    rw [show vector π 0 = 0 by ext; simp [vector]]
    exact M.zero_mem
  | add f g _ _ hf hg =>
    rw [show vector π (f+g) = vector π f + vector π g by ext; simp [vector]]
    exact M.add_mem hf hg
  | smul c f hf ih =>
    rw [smul_eq_mul,show vector π (c*f) = π c • vector π f by
      ext; simp [vector,pderiv_mul,kill f hf]]
    exact M.smul_mem _ ih

-- Using a test derivation into the quotient by the old gradient rows
-- avoids any choice of a basis of the conormal module.
theorem conormal (π : S →+* E) (H : Set S) (a : S)
    [Algebra (S ⧸ Ideal.span H) E] (W : Submonoid (S ⧸ Ideal.span H)) [IsLocalization W E]
    (fac : ∀ x, π x = algebraMap (S ⧸ Ideal.span H) E (Ideal.Quotient.mk _ x))
    (base : ∀ c : k, π (algebraMap k S c) = algebraMap k E c)
    (b : S) (α : E) {n : ℕ} (c : Fin n → E) (g : Fin n → S)
    (eq : D k E (π b) = α • D k E (π a) + ∑ j, c j • D k E (π (g j))) :
    vector π b - (∑ j, c j • vector π (g j)) ∈
      Submodule.span E (Set.range fun z : ↥(insert a H) => vector π z.val) := by
  let M := Submodule.span E (Set.range fun z : ↥(insert a H) => vector π z.val)
  let δ := fun x => M.mkQ (vector π x)
  have add (x y : S) : δ (x+y) = δ x + δ y := by
    unfold δ
    rw [← map_add]
    congr 1
    ext
    simp [vector]
  have prod (x y : S) : δ (x*y) = π x • δ y + π y • δ x := by
    unfold δ
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext
    simp only [vector,pderiv_mul,map_add,map_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [add_comm,mul_comm _ (π y)]
  have constant (r : k) : δ (algebraMap k S r) = 0 := by
    unfold δ
    rw [show vector π (algebraMap k S r) = 0 by
      ext; simp [vector,Derivation.map_algebraMap],map_zero]
  have kill : ∀ x ∈ Ideal.span H, π x = 0 := by
    intro x hx
    rw [fac,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  have vanish (x : S) (hx : x ∈ Ideal.span H) : δ x = 0 :=
    (Submodule.Quotient.mk_eq_zero M).mpr (generate π H a kill x hx)
  obtain ⟨d,hd⟩ := LocalDifferential.extend (Ideal.span H) W π fac base δ add constant prod vanish
  have zero : δ a = 0 := (Submodule.Quotient.mk_eq_zero M).mpr
    (Submodule.subset_span ⟨⟨a,Set.mem_insert _ _⟩,rfl⟩)
  have e := congrArg d.liftKaehlerDifferential eq
  simp only [map_add,map_sum,map_smul,Derivation.liftKaehlerDifferential_comp_D,hd,zero,
    smul_zero,zero_add] at e
  apply (Submodule.Quotient.mk_eq_zero M).mp
  rw [← Submodule.mkQ_apply,map_sub,map_sum,sub_eq_zero]
  simp only [map_smul]
  exact e

variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
variable (A : Model (MvPolynomial σ k ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a))
def image : S →+* E := A.red.comp (A.incl.comp (Ideal.Quotient.mk _))

def Expansion (b : S) : Prop := ∃ (n : ℕ) (α : E) (c : Fin n → E) (g : Fin n → S),
  (∀ j, Small A (c j)) ∧ D k E (image A b) = α • D k E (image A a) +
    ∑ j, c j • D k E (image A (g j))

theorem rowOfExpansion (H : Set S)
    [Algebra (S ⧸ Ideal.span H) E] (W : Submonoid (S ⧸ Ideal.span H)) [IsLocalization W E]
    (fac : ∀ x, image A x = algebraMap (S ⧸ Ideal.span H) E (Ideal.Quotient.mk _ x))
    (base : ∀ c : k, image A (algebraMap k S c) = algebraMap k E c)
    (b : S) (ex : Expansion A b) : RedRow A H b := by
  obtain ⟨n,α,c,g,sm,eq⟩ := ex
  exact ⟨n,c,g,sm,conormal _ H a W fac base b α c g eq⟩

end R6.Conormal
