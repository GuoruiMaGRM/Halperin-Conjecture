import BranchPass
namespace R6.TwoStep
noncomputable section
variable {B L T : Type} [CommRing B] [CommRing L] [CommRing T]
variable {U : Submonoid B} {h : B}

structure Pair (B : Type) [CommRing B] (h : B) where
  U : Submonoid B
  frame : Denominator.Frame B h U
  T : Type
  [ringT : CommRing T]
  R : Subring T
  [alg : Algebra B R]
  [loc : IsLocalization U R]
  [invert : IsLocalization.Away (algebraMap B R h) T]

attribute [instance] Pair.ringT Pair.alg Pair.loc Pair.invert

theorem invertRegular (D : Denominator.Frame B h U) : h ∈ nonZeroDivisors B := by
  exact D.eq.symm ▸ (show algebraMap (Polynomial D.A) B Polynomial.X ∈ nonZeroDivisors B from
    Denominator.regular Polynomial.X_ne_zero)

variable [Algebra B L] [Algebra L T]

theorem inject (D : Denominator.Frame B h U) [IsLocalization U L]
    [IsLocalization.Away (algebraMap B L h) T] :
    Function.Injective (algebraMap L T) := by
  apply IsLocalization.injective (M := Submonoid.powers (algebraMap B L h))
  exact Submonoid.powers_le.mpr (IsLocalization.nonZeroDivisors_le_comap U L (invertRegular D))

-- Transport the first localization to its image in the second.
def asRange (L T : Type) [CommRing L] [CommRing T] [Algebra B L] [Algebra L T]
    (D : Denominator.Frame B h U) [IsLocalization U L]
    [IsLocalization.Away (algebraMap B L h) T] : Pair B h := by
  let f := algebraMap L T
  let R := f.range
  let g : L →+* R := f.rangeRestrict
  letI : Algebra B R := (g.comp (algebraMap B L)).toAlgebra
  have inj : Function.Injective (algebraMap B R) := by
    intro x y e
    exact IsLocalization.injective L (Denominator.onRing D)
      (inject D (T:=T) (L:=L) (congrArg Subtype.val e))
  letI : IsLocalization U R :=
    { map_units' := fun s => (IsLocalization.map_units L s).map g
      surj' := fun z => by
        obtain ⟨x,rfl⟩ := f.rangeRestrict_surjective z
        obtain ⟨⟨a,s⟩,eq⟩ := IsLocalization.surj U x
        refine ⟨(a,s),?_⟩
        exact (map_mul g x (algebraMap B L s.val)).symm.trans (congrArg g eq)
      exists_of_eq := fun {_ _} e => ⟨1,by rw [inj e]⟩ }
  letI : IsLocalization.Away (algebraMap B R h) T :=
    IsLocalization.Away.mk _ (IsLocalization.Away.algebraMap_isUnit (S:=T) (algebraMap B L h))
      (fun x => by
        obtain ⟨n,a,eq⟩ := IsLocalization.Away.surj (algebraMap B L h) x
        exact ⟨n,g a,eq⟩)
      (fun a b eq => ⟨0,by rw [show a = b from Subtype.ext eq]⟩)
  exact { U := U, frame := D, T := T, R := R }

def build (D : Denominator.Frame B h U) : Pair B h :=
  asRange (Localization U) (Localization.Away (algebraMap B (Localization U) h)) D

variable (D : Pair B h)
def incl : B →+* D.T := D.R.subtype.comp (algebraMap B D.R)

theorem faithful : Function.Injective (incl D) :=
  Subtype.val_injective.comp (IsLocalization.injective D.R (Denominator.onRing D.frame))

theorem characteristic (p : ℕ) [CharP B p] : CharP D.T p :=
  charP_of_injective_ringHom (faithful D) p

abbrev Pair.E (D : Pair B h) := D.T ⧸ nilradical D.T

def red : D.T →+* D.E := Ideal.Quotient.mk (nilradical D.T)

theorem reduced : IsReduced D.E := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  exact Ideal.radical_isRadical _

theorem kernel (x : B) : red D (incl D x) = 0 ↔ IsNilpotent x := by
  rw [red,Ideal.Quotient.eq_zero_iff_mem,mem_nilradical]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,faithful D (by rw [map_pow,hn,map_zero])⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [← map_pow,hn,map_zero]⟩
end
end R6.TwoStep
