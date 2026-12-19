import GenericFinite
import Reduction
import ProductSpan
namespace R6.BranchPass
open MvPolynomial PowerTransfer ReducedRow Conormal Branch Transition KaehlerDifferential Filter
open RingTheory.Sequence
noncomputable section
variable {k σ : Type} [Field k]
local notation "S" => MvPolynomial σ k

-- All the inputs of a single stage are independent of u, the column,
-- and the next row. No Pass or reduced gradient identity is a field.
structure Data (p : ℕ) (P : List S) (a : S) (H : Set S) where
  T : Type
  E : Type
  [ringT : CommRing T]
  [ringE : CommRing E]
  [algE : Algebra k E]
  [charT : CharP T p]
  rings : Stage.Rings (S ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a)
  gen : Ideal.span H = (Ideal.ofList P).radical
  base : ∀ c : k, image (Stage.model rings) (algebraMap k S c) = algebraMap k E c
  n : ℕ
  g : Fin n → S
  branch : MaximalSpectrum rings.N → Place k E σ (image (Stage.model rings)) a g
  [algN : ∀ i, Algebra rings.N (branch i).V]
  [atPrime : ∀ i, IsLocalization.AtPrime (branch i).V i.asIdeal]
  compat : ∀ i, ∀ z : rings.N, (branch i).ρ z = (branch i).θ (algebraMap rings.N (branch i).V z)

attribute [instance] Data.ringT Data.ringE Data.algE Data.charT Data.algN Data.atPrime

variable {p : ℕ} {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
  {H K : Set (MvPolynomial σ k)}

abbrev Data.A (X : Data p P a H) := Stage.model X.rings

def Data.charts (X : Data p P a H) : Atlas X.A X.g where
  branch := X.branch
  algN := X.algN
  atPrime := X.atPrime
  compat := X.compat
  sub := X.rings.sub
  inv := Stage.unit X.rings

theorem redrow (X : Data p P a H) (b : S)
    (hb : b ∈ (Cancellation.plus (Ideal.ofList P) a).radical) :
    RedRow X.A H b := by
  letI : IsArtinianRing X.T := GenericFinite.generic X.rings
  obtain ⟨d,pick,bij⟩ := Branch.split X.A X.charts
  obtain ⟨α,c,h⟩ := ProductSpan.expansion (fun i => X.charts.branch (pick i))
    X.charts.inv bij (D k X.E (image X.A b))
  exact Reduction.row X.rings X.gen X.base b
    (Branch.expand X.A X.charts hb α c h)

variable [Fintype σ] [Fact p.Prime]

theorem pass (X : Data p P a H) (finite : K.Finite)
    (rad : ∀ b ∈ K, b ∈ (Cancellation.plus (Ideal.ofList P) a).radical) :
    ∀ᶠ u : ℕ in atTop, Pass P (p^u) a H K :=
  ReducedRow.pass X.A p finite (fun b hb => redrow X b (rad b hb))

omit [Fintype σ] in
theorem synchronize (O : List σ) (Q : List σ → σ → ℕ → Prop)
    (h : ∀ P i l, O = P ++ i::l → ∀ᶠ u : ℕ in atTop, Q P i u) :
    ∀ᶠ u : ℕ in atTop, ∀ P i l, O = P ++ i::l → Q P i u := by
  induction O generalizing Q with
  | nil =>
    filter_upwards with u P i l e
    simp at e
  | cons x xs ih =>
    have rest := ih (fun P i => Q (x::P) i) (fun P i l e => h (x::P) i l (by simp [e]))
    filter_upwards [h [] x xs rfl,rest] with u first later
    intro P i l e
    cases P with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      rw [← e.1]
      exact first
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at e
      rw [← e.1]
      exact later _ _ l e.2

omit [Fintype σ] [Fact p.Prime] in
theorem nextRadical {O : List σ} (f : σ → S) (G : ℕ → Set S)
    (geom : ∀ P i l, O = P ++ i::l → Nonempty (Data p (P.map f) (f i) (G P.length)))
    (terminal : ∀ b ∈ G O.length, b ∈ (Ideal.ofList (O.map f)).radical)
    (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l)
    (b : S) (hb : b ∈ G (P.length+1)) :
    b ∈ (Cancellation.plus (Ideal.ofList (P.map f)) (f i)).radical := by
  have mem : b ∈ G (P ++ [i]).length := by simpa using hb
  suffices b ∈ (Ideal.ofList ((P ++ [i]).map f)).radical by
    simpa only [List.map_append,List.map_singleton,Ideal.ofList_append,
      Ideal.ofList_singleton,Cancellation.plus] using this
  cases l with
  | nil => subst O; exact terminal b mem
  | cons j l =>
    obtain ⟨Y⟩ := geom (P ++ [i]) j l (by simp [e])
    rw [← Y.gen]
    exact Ideal.subset_span mem

theorem common {O : List σ} (f : σ → S) (G : ℕ → Set S)
    (geom : ∀ P i l, O = P ++ i::l → Nonempty (Data p (P.map f) (f i) (G P.length)))
    (finite : ∀ j, (G j).Finite)
    (terminal : ∀ b ∈ G O.length, b ∈ (Ideal.ofList (O.map f)).radical) :
    ∃ u : ℕ, 0 < u ∧ ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^u) (f i) (G P.length) (G (P.length+1)) := by
  have ev := synchronize O (fun P i u =>
    Pass (P.map f) (p^u) (f i) (G P.length) (G (P.length+1)))
    (fun P i l e => pass (geom P i l e).some (finite _) (nextRadical f G geom terminal P i l e))
  exact ((eventually_gt_atTop 0).and ev).exists

theorem vanish {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
    {O : List σ} {G : ℕ → Set (MvPolynomial σ k)} [CharP k p]
    (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (all : ∀ i, i ∈ O)
    (reg : IsRegular S (O.map f)) (order : O.Pairwise (fun i j => d i ≤ d j))
    (empty : G 0 = ∅) (last : ∀ i : σ, X i ∈ G O.length)
    (bound : ∀ P i l, O = P ++ i::l → ∀ x ∈ G P.length, ∀ j ∈ x.vars, w j ≤ d i)
    (geom : ∀ P i l, O = P ++ i::l → Nonempty (Data p (P.map f) (f i) (G P.length)))
    (finite : ∀ j, (G j).Finite)
    (terminal : ∀ b ∈ G O.length, b ∈ (Ideal.ofList (O.map f)).radical)
    (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 := by
  obtain ⟨u,_,tr⟩ := common f G geom finite terminal
  exact DivisionTheorem.vanish p u hom pos all reg order empty last bound tr s hs δ low

omit [Fact p.Prime] in
theorem terminalFinite (J : Ideal S) (nil : ∀ i, X i ∈ J.radical) :
    Module.Finite k (S ⧸ J) := by
  letI : Algebra.IsIntegral k (S ⧸ J) := by
    constructor
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
      exact isIntegral_algebraMap
    | add a b ha hb => rw [map_add]; exact ha.add hb
    | mul_X a i ha =>
      rw [map_mul]
      apply ha.mul
      obtain ⟨n,hn⟩ := nil i
      refine ⟨Polynomial.X^n,Polynomial.monic_X_pow n,?_⟩
      change Polynomial.aeval (Ideal.Quotient.mk J (X i)) ((Polynomial.X : Polynomial k)^n) = 0
      rw [map_pow,Polynomial.aeval_X,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
      exact hn
  exact Algebra.IsIntegral.finite

omit [Fact p.Prime] in
theorem frames {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
    {O : List σ} {G : ℕ → Set (MvPolynomial σ k)}
    (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (reg : IsRegular S (O.map f))
    (last : ∀ i : σ, X i ∈ G O.length)
    (terminal : ∀ b ∈ G O.length, b ∈ (Ideal.ofList (O.map f)).radical)
    (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l) :
    ∃ U : Submonoid (S ⧸ Ideal.ofList (P.map f)),
      Nonempty (Denominator.Frame (S ⧸ Ideal.ofList (P.map f))
        (Ideal.Quotient.mk _ (f i)) U) := by
  have fin := terminalFinite (Ideal.ofList (O.map f)) (fun j => terminal _ (last j))
  have eq : O.map f = P.map f ++ f i :: l.map f := by rw [e,List.map_append,List.map_cons]
  have hreg : IsRegular S (P.map f ++ f i :: l.map f) := eq ▸ reg
  have hh : ∀ x ∈ P.map f ++ f i :: l.map f, ∃ n, 0 < n ∧ IsWeightedHomogeneous w x n := by
    rw [← eq]
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,pos j,hom j⟩
  obtain ⟨A,r,dom,φ,_,_,_,witness⟩ := ParameterRing.atStage w _ _ _ hreg hh
    (FreeTower.transport _ _ (congrArg Ideal.ofList eq) fin)
  exact ⟨_,witness⟩
end
end R6.BranchPass
