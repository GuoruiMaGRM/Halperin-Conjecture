import Standard.LocalProduct
import Standard.VertexSerre
import Standard.SerreLifting
import Standard.VertexRing
noncomputable section
namespace Standard.SerreEight
open R6.SerreSpaces Based Coeff
open scoped TensorProduct
variable (f : Fibration) (x : fibre f)

/-- The one-vertex systems of II §3, on the actual fibre groups.
Over the simply connected bases used below the action is unique. -/
abbrev Systems := ∀ q, System f.b (HV x q)
abbrev Page (i n : ℕ) := Vertex.page f.p x.val 2 i n
/-- Serre II §8 Prop. 6, inverse directions on cocycles. -/
abbrev PropositionSix (T : Systems f x) :=
  ∀ i q, Identification (T q) i (Page f x i (i+q))

/-- Theorem 3 for that same identification. Both outputs are written in
the direct sum to avoid a cast along (i+j)+(q+t)=(i+q)+(j+t). -/
def TheoremThree (T : Systems f x) (A : PropositionSix f x T) : Prop :=
  ∀ i q j t (a : localCycles (T q) i) (d : localCycles (T t) j)
    (c : localCycles (T (q+t)) (i+j)),
    localCup (T t) a.val d.val c.val →
    Vertex.put f.p x.val 2 (i+j) ((i+q)+(j+t))
      (Vertex.product f.p x.val 2 i j (i+q) (j+t) ((A i q).send a) ((A j t).send d)) =
    (-1:ℚ)^(q*j) • Vertex.put f.p x.val 2 (i+j) ((i+j)+(q+t)) ((A (i+j) (q+t)).send c)

/-- No finiteness condition, tensor comparison or multiplicative extension
is part of this source statement. We only need the simply connected case. -/
def source : Prop :=
  ∀ (g : Fibration) (y : fibre g), PathConnectedSpace (fibre g) →
    SerreLifting.ConditionR g.p → SimplyConnectedSpace g.base →
      ∃ (T : Systems g y) (A : PropositionSix g y T), TheoremThree g y T A

theorem negative (i n : ℕ) (h : n < i) (a : Page f x i n) : a = 0 := by
  obtain ⟨u,rfl⟩ := (Vertex.iso f.p x.val 2 i n).surjective a
  obtain ⟨z,rfl⟩ := (Filtration.relations f.p x.val 2 i n).mkQ_surjective u
  rw [← map_zero (Vertex.iso f.p x.val 2 i n)]
  apply congrArg
  apply (Filtration.exactClass f.p x.val z).mpr
  apply Filtration.low
  intro u hu _
  exact Filtration.topDegree f.p x.val (i:=i) (n:=n) (by omega) z.property.1 u hu

variable {f x} {T : Systems f x} (h : SimplyConnectedSpace f.base)
  (A : PropositionSix f x T) (fin : ∀ q, Module.Finite ℚ (HV x q))
def identify (h : SimplyConnectedSpace f.base) (A : PropositionSix f x T)
    (fin : ∀ q, Module.Finite ℚ (HV x q)) (i q : ℕ) :
    HV f.b i ⊗[ℚ] HV x q ≃ₗ[ℚ] Page f x i (i+q) :=
  letI := fin q
  Coeff.block h (A i q)

include h A fin in
theorem simple (law : TheoremThree f x T A) (s : Homology) (p : PathConnectedSpace (fibre f))
    {i q j t : ℕ} (a : ZV f.b i) (v : ZV x q) (d : ZV f.b j) (w : ZV x t) :
    Vertex.put f.p x.val 2 (i+j) ((i+q)+(j+t))
      (Vertex.product f.p x.val 2 i j (i+q) (j+t)
        (identify h A fin i q ((RV f.b i).mkQ a ⊗ₜ[ℚ] (RV x q).mkQ v))
        (identify h A fin j t ((RV f.b j).mkQ d ⊗ₜ[ℚ] (RV x t).mkQ w))) =
    (-1:ℚ)^(q*j) • Vertex.put f.p x.val 2 (i+j) ((i+j)+(q+t))
      (identify h A fin (i+j) (q+t)
        ((RV f.b (i+j)).mkQ (pairV s ⟨f.b,f.baseConn⟩ a d) ⊗ₜ[ℚ]
          (RV x (q+t)).mkQ (pairV s ⟨x,p⟩ v w))) := by
  letI : ∀ k, Module.Finite ℚ (HV x k) := fin
  simp only [identify,Coeff.blockPure]
  apply law
  exact simpleCup h (T t) a d (pairV s ⟨f.b,f.baseConn⟩ a d) rfl v w (pairV s ⟨x,p⟩ v w) rfl
end Standard.SerreEight
