import C7Power
noncomputable section
namespace R6.C7
open MvPolynomial PowerTransfer Conormal KaehlerDifferential Branch ReducedRow Transition Concrete
variable {k σ T E : Type} [Field k] [CommRing T] [CommRing E]
local notation "S" => MvPolynomial σ k
local notation "B" P:max => (MvPolynomial σ k ⧸ Ideal.ofList P)
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
variable (A : Model (MvPolynomial σ k ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a))
variable [Algebra k E] {n : ℕ} {g : Fin n → MvPolynomial σ k}
theorem deep (L : Atlas A g) (c : E) (d : ℕ) (le : ∀ i, (L.branch i).m+1 ≤ d)
    (pos : ∀ i, ∃ z, (L.branch i).ρ c =
      (L.branch i).θ ((L.branch i).π*z)) : Deep A c d := by
  obtain ⟨r,hr⟩ := L.inv.exists_right_inv
  have hc := detect A L c (fun i => by obtain ⟨z,hz⟩ := pos i; exact ⟨_,hz⟩)
  refine ⟨hc,r*c^d,detect A L _ ?_,?_⟩
  · intro i
    let Y := L.branch i
    obtain ⟨y,hy⟩ := Tame.powerQuotient Y.θ Y.unit (pos i) (le i)
    refine ⟨y,?_⟩
    change Y.ρ (r*c^d) = Y.θ y
    rw [map_mul,map_pow,hy,← Y.ram,Place.θ,← Y.agree,← mul_assoc,← map_mul,
      mul_comm r,hr,map_one,one_mul]
  · change c^d = image A a * (r*c^d)
    rw [← mul_assoc,hr,one_mul]

variable (D : Stage.Rings (MvPolynomial σ k ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a))
theorem rows {H : Set S} (gen : Ideal.span H = (Ideal.ofList P).radical)
    (base : ∀ c : k, image (Stage.model D) (algebraMap k S c) = algebraMap k E c)
    (L : Atlas (Stage.model D) g) (d : ℕ) (le : ∀ i, (L.branch i).m+1 ≤ d)
    (b : S) (hb : b ∈ (Cancellation.plus (Ideal.ofList P) a).radical) :
    ∃ c : Fin n → E, (∀ j, Deep (Stage.model D) (c j) d) ∧
    ReducedRow.row (Stage.model D) b - (∑ j, c j • ReducedRow.row (Stage.model D) (g j)) ∈
      Submodule.span E (Set.range fun z : ↥(insert a H) => ReducedRow.row (Stage.model D) z.val) := by
  letI : IsArtinianRing T := GenericFinite.generic D
  obtain ⟨u,pick,bij⟩ := Branch.split (Stage.model D) L
  obtain ⟨α,c,eq⟩ := ProductSpan.expansion (fun i => L.branch (pick i))
    L.inv bij (KaehlerDifferential.D k E (image (Stage.model D) b))
  refine ⟨c,fun j => deep _ L _ d le (fun i => coefficient (L.branch i) α c eq
    (Branch.radical _ (vanishing _ L i) hb) j),?_⟩
  let Q := S ⧸ Ideal.span H
  let f : Q →+* E := Ideal.Quotient.lift (Ideal.span H) (image (Stage.model D))
    (fun x hx => (Reduction.kernel D x).mpr (gen ▸ hx))
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro e
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [gen]; exact (Reduction.kernel D x).mp e)
  letI : Algebra Q E := f.toAlgebra
  let W : Submonoid Q := (IsUnit.submonoid E).comap f
  letI : IsLocalization W E :=
    { map_units' := fun y => y.property
      surj' := fun z => by
        obtain ⟨x,s,u,e⟩ := Reduction.fractions D z
        exact ⟨(Ideal.Quotient.mk _ x,⟨Ideal.Quotient.mk _ s,u⟩),e⟩
      exists_of_eq := fun {_ _} e => ⟨1,by rw [inj e]⟩ }
  exact conormal _ H a W (fun _ => rfl) base b α c g eq

variable [Fintype σ] (p : ℕ) [Fact p.Prime] [CharP T p]
theorem pass {H K : Set S} (gen : Ideal.span H = (Ideal.ofList P).radical)
    (base : ∀ c : k, image (Stage.model D) (algebraMap k S c) = algebraMap k E c)
    (L : Atlas (Stage.model D) g) (d : ℕ) (le : ∀ i, (L.branch i).m+1 ≤ d)
    {m r : ℕ} (kill : Kill T (p^r))
    (more : 0 < n → Kill (B P ⧸ Ideal.span {Ideal.Quotient.mk _ a}) (p^r) ∧
      ∃ M, Clear (Stage.model D) M ∧ d*M ≤ p^m)
    (rad : ∀ b ∈ K, b ∈ (Cancellation.plus (Ideal.ofList P) a).radical) :
    Pass P (p^(m+r)) a H K := by
  intro v va vh b hb
  let A := Stage.model D
  let u := m+r
  obtain ⟨c,small,mem⟩ := rows D gen base L d le b (rad b hb)
  obtain ⟨y,ey,ann⟩ := liftSpan A.red A.onto
    (fun z : ↥(insert a H) => grad A z.val) _ mem
  choose t ht using fun j => A.onto (c j)
  let w := y + ∑ j, t j • grad A (g j)
  have eq : down A.red w = row A b := by
    have hy : down A.red y = row A b - ∑ j, c j • row A (g j) := ey
    rw [eq_sub_iff_add_eq] at hy
    rw [← hy]
    ext i
    simp [down,w,row,Finset.sum_apply,ht]
  have eu : ∀ i, iterateFrobenius T p u (grad A b i) =
      iterateFrobenius T p u (w i) :=
    fun i => equal A p (later p kill m) _ _ (congrFun eq.symm i)
  have cu : ∀ j, ∃ z ∈ A.R,
      iterateFrobenius T p u (t j) = A.incl (Ideal.Quotient.mk _ a) * z := by
    intro j
    obtain ⟨sp,M,cl,bound⟩ := more (Nat.zero_lt_of_lt j.isLt)
    apply liftPower A p cl bound kill (special D sp)
    rw [ht]
    exact small j
  let F := iterateFrobenius T p u
  have zero : dot F (A.incl ∘ v) y = 0 := by
    apply ann
    rintro ⟨z,hz⟩
    rw [dotPair A p (m+r)]
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [va,map_zero]
    · rw [vh z hz,map_zero]
  choose z hz ez using cu
  let d := fun j => A.incl (pairing (Ideal.ofList P) (p^u) (g j) v)
  apply PowerTransfer.contract A _ (∑ j, z j * d j)
  · exact A.R.sum_mem fun j _ => A.R.mul_mem (hz j) (A.contains _)
  rw [← dotPair A p (m+r)]
  have e : dot F (A.incl ∘ v) (grad A b) = dot F (A.incl ∘ v) w :=
    Finset.sum_congr rfl fun i _ => congrArg (fun x => x * A.incl (v i)) (eu i)
  rw [e, dotAdd,zero,zero_add,dotSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [dotScale,ez,dotPair A p (m+r),mul_assoc]

end R6.C7
