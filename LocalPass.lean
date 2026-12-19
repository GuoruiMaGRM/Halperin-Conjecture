import Normalization
import Valuation
import BranchConstruction
import StageChoice
namespace R6.LocalPass
open MvPolynomial FreeStep FreeTower TwoStep ReducedFibre Canonical IsLocalRing
noncomputable section
variable {k σ A : Type} [Field k] [CommRing A]
local notation "S" => MvPolynomial σ k

theorem coordinates {l : List S} {φ : A →+* S} (built : Built l A φ) :
    ∃ u : MvPolynomial (Fin l.length) k →+* A, Function.Injective u ∧
      (∀ c, φ (u (C c)) = C c) ∧ (∀ i, φ (u (X i)) = l.get i) := by
  induction built with
  | nil =>
    let e := isEmptyRingEquiv k (Fin 0)
    exact ⟨e.toRingHom,e.injective,fun c => congrArg C (e.apply_symm_apply c),fun i => Fin.elim0 i⟩
  | @cons l A r φ h _ ih =>
    obtain ⟨u,hu,hc,hx⟩ := ih
    let e := finSuccEquiv k l.length
    refine ⟨(Polynomial.mapRingHom u).comp e.toRingEquiv.toRingHom,
      (Polynomial.map_injective u hu).comp e.injective,?_,?_⟩
    · intro c
      change extend φ h (Polynomial.map u (e (C c))) = C c
      have eq : e (C c) = Polynomial.C (C c) := e.commutes c
      rw [eq,Polynomial.map_C,FreeStep.const,hc]
    · intro i
      change Fin (l.length + 1) at i
      change extend φ h (Polynomial.map u (finSuccEquiv k l.length (X i))) = _
      cases i using Fin.cases with
      | zero => rw [finSuccEquiv_X_zero,Polynomial.map_X,FreeStep.var]; rfl
      | succ j => rw [finSuccEquiv_X_succ,Polynomial.map_C,FreeStep.const,hx]; rfl

variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
theorem residueOfUnits {L : Type} [CommRing L] [IsLocalRing L] [Algebra k L]
    (l : List S) (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) (v : (S ⧸ Ideal.ofList P) →+* L)
    (base : ∀ x : k, algebraMap k L x = v (Ideal.Quotient.mk _ (C x)))
    (unit : ∀ s : D.U, IsUnit (v s.val)) :
    Function.Injective (LocalBasis.resMap k
      (fun j : Fin l.length => v (Ideal.Quotient.mk _ (l.get j)))) := by
  obtain ⟨φ,built,den⟩ := tail
  obtain ⟨u,hu,hc,hx⟩ := coordinates built
  let f := (residue L).comp (v.comp (Ideal.Quotient.mk (Ideal.ofList P)))
  let t := fun j : Fin l.length => v (Ideal.Quotient.mk _ (l.get j))
  have formula : LocalBasis.resMap k t = f.comp (φ.comp u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change residue _ (aeval t (C c)) = f (φ (u (C c)))
      rw [aeval_C,hc]
      exact congrArg (residue L) (base c)
    · intro j
      change residue _ (aeval t (X j)) = f (φ (u (X j)))
      rw [aeval_X,hx]
      rfl
  change Function.Injective (LocalBasis.resMap k t)
  rw [formula,injective_iff_map_eq_zero]
  intro z hz
  by_contra ne
  have nz : u z ≠ 0 := fun e => ne (hu (e.trans (map_zero u).symm))
  have mem : Ideal.Quotient.mk (Ideal.ofList P) (φ (u z)) ∈ D.U := by
    apply den.ge
    refine ⟨Polynomial.C (u z),?_,?_⟩
    · exact fun div => nz (by simpa using Polynomial.X_dvd_iff.mp div)
    · rw [RingHom.comp_apply,FreeStep.const]
  exact ((unit ⟨_,mem⟩).map (residue L)).ne_zero hz

set_option maxHeartbeats 120000 in
theorem residueIndependent (l : List S) (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) (M : MaximalSpectrum (closure D)) :
    letI := algV D M k
    Function.Injective (LocalBasis.resMap k
      (fun j : Fin l.length => intoV D M (Ideal.Quotient.mk _ (l.get j)))) := by
  letI := algV D M k
  change Function.Injective (LocalBasis.resMap k (fun j : Fin l.length => intoV D M (Ideal.Quotient.mk (Ideal.ofList P) (l.get j))))
  have aux := @residueOfUnits k σ inferInstance P a (V D M) inferInstance inferInstance (algV D M k) l D tail (intoV D M)
  apply aux
  · intro c
    rfl
  · intro s
    unfold intoV intoN
    simp only [RingHom.comp_apply]
    exact ((IsLocalization.map_units D.R s).map (algebraMap D.R (closure D))).map
      (algebraMap (closure D) (V D M))
 
variable [Fintype σ]

def Criterion (l : List S) (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) : Prop :=
  ∀ M : MaximalSpectrum (closure D),
    letI := algV D M k
    (¬ ringChar k ∣ Normalization.index tail M) ∧
    LocalBasis.Separable (residueIndependent l D tail M)

theorem conditions (l : List S) (D : Pair (S ⧸ Ideal.ofList P) (Ideal.Quotient.mk _ a))
    (tail : StageChoice.FromTail P a l D) (ok : Criterion l D tail) :
    BranchConstruction.Conditions k D (fun j : Fin l.length => Ideal.Quotient.mk _ (l.get j)) :=
  by
    letI := Normalization.stage tail
    refine ⟨Normalization.stage tail,fun M => ⟨?_,residueIndependent l D tail M,(ok M).2⟩⟩
    obtain ⟨π,v,m,g,u,e⟩ := Valuation.factor D M
    exact ⟨π,v,m,g,u,by rw [← Valuation.index_eq D M π v (m+1) g u e]; exact (ok M).1,e⟩

end
end R6.LocalPass
namespace R6.LocalPass
open MvPolynomial RingTheory.Sequence StageChoice BranchConstruction Transition
noncomputable section
variable {k σ : Type} [Field k] [Fintype σ] {p : ℕ} [Fact p.Prime] [CharP k p]
local notation "S" => MvPolynomial σ k
variable {O : List σ} {w d : σ → ℕ} {f : σ → MvPolynomial σ k}
    {G : ℕ → Set (MvPolynomial σ k)}
variable (hom : ∀ i, IsWeightedHomogeneous w (f i) (d i))
    (pos : ∀ i, 0 < d i) (reg : IsRegular (MvPolynomial σ k) (O.map f))
    (last : ∀ i : σ, X i ∈ G O.length)
    (terminal : ∀ b ∈ G O.length, b ∈ (Ideal.ofList (O.map f)).radical)

def Branches : Prop :=
  ∀ (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l),
    Criterion (l.map f) (chosen hom pos reg (fun j => terminal _ (last j)) P i l e)
      (stage hom pos reg (fun j => terminal _ (last j)) P i l e).choose_spec

def Generators (O : List σ) (f : σ → S) (G : ℕ → Set S) : Prop :=
  ∀ P i l, O = P ++ i::l → Ideal.span (G P.length) = (Ideal.ofList (P.map f)).radical

variable (gen : Generators O f G) (geo : Branches hom pos reg last terminal)

include gen geo p in
omit [Fact p.Prime] in
theorem supply (P : List σ) (i : σ) (l : List σ) (e : O = P ++ i::l) :
    Nonempty (BranchPass.Data p (P.map f) (f i) (G P.length)) := by
  have eq : O.map f = P.map f ++ f i :: l.map f := by rw [e,List.map_append,List.map_cons]
  exact data (chosen hom pos reg (fun j => terminal _ (last j)) P i l e)
    (fun j : Fin (l.map f).length => (l.map f).get j) _ (gen P i l e)
    (proper (P.map f) (f i :: l.map f) (eq ▸ reg)) (conditions _ _ _ (geo P i l e))

include gen geo p in
theorem common (finite : ∀ j, (G j).Finite) :
    ∃ u : ℕ, 0 < u ∧ ∀ P i l, O = P ++ i::l →
      Pass (P.map f) (p^u) (f i) (G P.length) (G (P.length+1)) :=
  BranchPass.common f G (supply hom pos reg last terminal gen geo) finite terminal

include gen geo p in
theorem vanish (all : ∀ i, i ∈ O) (order : O.Pairwise (fun i j => d i ≤ d j))
    (empty : G 0 = ∅) (finite : ∀ j, (G j).Finite)
    (bound : ∀ P i l, O = P ++ i::l → ∀ x ∈ G P.length, ∀ j ∈ x.vars, w j ≤ d i)
    (s : ℤ) (hs : 0 < s)
    (δ : Derivation k (S ⧸ Ideal.span (Set.range f)) (S ⧸ Ideal.span (Set.range f)))
    (low : DivisionTheorem.Lowers w (Ideal.span (Set.range f)) s δ) : δ = 0 := by
  obtain ⟨u,_,tr⟩ := common (p:=p) hom pos reg last terminal gen geo finite
  exact DivisionTheorem.vanish p u hom pos all reg order empty last bound tr s hs δ low
end
end R6.LocalPass
