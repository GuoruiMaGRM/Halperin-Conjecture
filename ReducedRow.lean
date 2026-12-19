import PowerTransfer
namespace R6.ReducedRow
open Filter MvPolynomial Concrete PowerTransfer Transition
noncomputable section
variable {T E σ : Type} [CommRing T] [CommRing E] [Fintype σ]

def dot (F : T →+* T) (v x : σ → T) : T := ∑ i, F (x i) * v i
theorem dotAdd (F : T →+* T) (v x y : σ → T) :
    dot F v (x+y) = dot F v x + dot F v y := by
  simp only [dot,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
theorem dotScale (F : T →+* T) (v x : σ → T) (c : T) :
    dot F v (c • x) = F c * dot F v x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]
theorem dotSum {I : Type} (F : T →+* T) (v : σ → T) (x : I → σ → T) (s : Finset I) :
    dot F v (∑ i ∈ s, x i) = ∑ i ∈ s, dot F v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert i s hi ih => rw [Finset.sum_insert hi,dotAdd,ih,Finset.sum_insert hi]

def down (ρ : T →+* E) (x : σ → T) := fun i => ρ (x i)

theorem liftSpan {I : Type} (ρ : T →+* E) (onto : Function.Surjective ρ)
    (g : I → σ → T) (x : σ → E)
    (mem : x ∈ Submodule.span E (Set.range fun i => down ρ (g i))) :
    ∃ y : σ → T, down ρ y = x ∧ ∀ (F : T →+* T) (v : σ → T),
      (∀ i, dot F v (g i) = 0) → dot F v y = 0 := by
  induction mem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ⟨g i,rfl,fun _ _ h => h i⟩
  | zero => exact ⟨0,by ext; simp [down],by intros; simp [dot]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,rfl,ea⟩ := ha
    obtain ⟨b,rfl,eb⟩ := hb
    refine ⟨a+b,by ext; simp [down],?_⟩
    intro F v hv
    rw [dotAdd,ea F v hv,eb F v hv,zero_add]
  | smul c _ _ ih =>
    obtain ⟨a,rfl,ea⟩ := ih
    obtain ⟨t,rfl⟩ := onto c
    refine ⟨t • a,by ext; simp [down],?_⟩
    intro F v hv
    rw [dotScale,ea F v hv,mul_zero]

variable {k : Type} [Field k]
local notation "S" => MvPolynomial σ k
local notation "B" P:max => (MvPolynomial σ k ⧸ Ideal.ofList P)
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
variable (A : Model (MvPolynomial σ k ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a))
omit [Fintype σ] in
def grad (f : S) : σ → T := fun i => A.incl (Ideal.Quotient.mk _ (pderiv i f))
omit [Fintype σ] in
def row (f : S) := down A.red (grad A f)

def RedRow (H : Set S) (b : S) : Prop :=
  ∃ (n : ℕ) (c : Fin n → E) (g : Fin n → S),
    (∀ j, Small A (c j)) ∧
    row A b - (∑ j, c j • row A (g j)) ∈
      Submodule.span E (Set.range fun z : ↥(insert a H) => row A z.val)

variable (p : ℕ) [Fact p.Prime] [CharP T p]
theorem dotPair (u : ℕ) (v : σ → B P) (f : S) :
    dot (iterateFrobenius T p u) (A.incl ∘ v) (grad A f) =
      A.incl (pairing (Ideal.ofList P) (p^u) f v) := by
  simp only [dot,grad,pairing,Function.comp_apply,iterateFrobenius_def,map_sum,map_mul,map_pow]

theorem fromRow {H : Set (MvPolynomial σ k)} {b : MvPolynomial σ k} (hb : RedRow A H b) :
    ∀ᶠ u : ℕ in atTop, ∀ v : σ → B P,
      pairing (Ideal.ofList P) (p^u) a v = 0 →
      (∀ g ∈ H, pairing (Ideal.ofList P) (p^u) g v = 0) →
      ∃ z, pairing (Ideal.ofList P) (p^u) b v = Ideal.Quotient.mk _ a * z := by
  obtain ⟨n,c,g,small,mem⟩ := hb
  obtain ⟨y,ey,kill⟩ := liftSpan A.red A.onto
    (fun z : ↥(insert a H) => grad A z.val) _ mem
  choose t ht using fun j => A.onto (c j)
  let w := y + ∑ j, t j • grad A (g j)
  have eq : down A.red w = row A b := by
    have hy : down A.red y = row A b - ∑ j, c j • row A (g j) := ey
    rw [eq_sub_iff_add_eq] at hy
    rw [← hy]
    ext i
    simp [down,w,row,Finset.sum_apply,ht]
  have ev : ∀ᶠ u : ℕ in atTop, ∀ i, iterateFrobenius T p u (grad A b i) =
      iterateFrobenius T p u (w i) :=
    eventually_all.mpr fun i => eventuallyEqual A p _ _ (congrFun eq.symm i)
  have ec : ∀ᶠ u : ℕ in atTop, ∀ j, ∃ z ∈ A.R,
      iterateFrobenius T p u (t j) = A.incl (Ideal.Quotient.mk _ a) * z :=
    eventually_all.mpr fun j => eventuallySmall A p _ (by rw [ht]; exact small j)
  filter_upwards [ev,ec] with u eu cu
  intro v va vh
  let F := iterateFrobenius T p u
  have zero : dot F (A.incl ∘ v) y = 0 := by
    apply kill
    rintro ⟨z,hz⟩
    rw [dotPair A p]
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [va,map_zero]
    · rw [vh z hz,map_zero]
  choose z hz ez using cu
  let d := fun j => A.incl (pairing (Ideal.ofList P) (p^u) (g j) v)
  apply PowerTransfer.contract A _ (∑ j, z j * d j)
  · exact A.R.sum_mem fun j _ => A.R.mul_mem (hz j) (A.contains _)
  rw [← dotPair A p]
  have e : dot F (A.incl ∘ v) (grad A b) = dot F (A.incl ∘ v) w :=
    Finset.sum_congr rfl fun i _ => congrArg (fun x => x * A.incl (v i)) (eu i)
  rw [e, dotAdd,zero,zero_add,dotSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotScale,ez,dotPair A p,mul_assoc]

theorem pass {H K : Set S} (finite : K.Finite) (rows : ∀ b ∈ K, RedRow A H b) :
    ∀ᶠ u : ℕ in atTop, Pass P (p^u) a H K := by
  have ev := (eventually_all_finite finite).mpr (fun b hb => fromRow A p (rows b hb))
  filter_upwards [ev] with u hu
  exact fun v va vh b hb => hu b hb v va vh
end
end R6.ReducedRow
