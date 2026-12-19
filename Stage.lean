import ParameterRing
import PowerTransfer
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Artinian.Ring
namespace R6.Stage
open PowerTransfer
noncomputable section
variable {B T E : Type} [CommRing B] [CommRing T] [CommRing E]

structure Rings (B T E : Type) [CommRing B] [CommRing T] [CommRing E] (h : B) where
  R : Subring T
  U : Submonoid B
  [alg : Algebra B R]
  [loc : IsLocalization U R]
  frame : Denominator.Frame B h U
  [invert : IsLocalization.Away (algebraMap B R h) T]
  red : T →+* E
  onto : Function.Surjective red
  ker : RingHom.ker red = nilradical T
  N : Subring E
  sub : ∀ y ∈ R, red y ∈ N
  [algN : Algebra R N]
  compat : ∀ z : R, (algebraMap R N z : E) = red z
  [finite : Module.Finite R N]

attribute [instance] Rings.alg Rings.loc Rings.invert Rings.algN Rings.finite
variable {h : B} (D : Rings B T E h)

def incl : B →+* T := D.R.subtype.comp (algebraMap B D.R)

theorem injective : Function.Injective (incl D) :=
  Subtype.val_injective.comp (IsLocalization.injective D.R (Denominator.onRing D.frame))

theorem unit : IsUnit (D.red (incl D h)) :=
  (IsLocalization.Away.algebraMap_isUnit (S := T) (algebraMap B D.R h)).map D.red

theorem fraction (z : T) (hz : z ∈ D.R) :
    ∃ x s : B, z * incl D s = incl D x ∧
    Function.Injective (fun y : B ⧸ Ideal.span {h} => Ideal.Quotient.mk _ s * y) := by
  obtain ⟨⟨x,s⟩,e⟩ := IsLocalization.surj D.U (⟨z,hz⟩ : D.R)
  refine ⟨x,s.val,congrArg Subtype.val e,?_⟩
  intro a b eq
  dsimp only at eq
  apply sub_eq_zero.mp
  apply Denominator.onQuotient D.frame s
  rw [mul_comm,mul_sub,eq,sub_self]

theorem away (x : E) : ∃ n : ℕ, ∃ y ∈ D.R, D.red (incl D h)^n*x = D.red y := by
  obtain ⟨t,rfl⟩ := D.onto x
  obtain ⟨n,r,e⟩ := IsLocalization.Away.surj (algebraMap B D.R h) t
  refine ⟨n,r,r.property,?_⟩
  rw [mul_comm,← map_pow,← map_mul]
  exact congrArg D.red e

theorem generators : ∃ (d : ℕ) (b : Fin d → E), ∀ x ∈ D.N, ∃ c : Fin d → T,
    (∀ j, c j ∈ D.R) ∧ x = ∑ j, D.red (c j) * b j := by
  obtain ⟨d,b,hb⟩ := Module.Finite.exists_fin (R := D.R) (M := D.N)
  refine ⟨d,fun i => b i,?_⟩
  intro x hx
  have mem : (⟨x,hx⟩ : D.N) ∈ Submodule.span D.R (Set.range b) := by rw [hb]; trivial
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun D.R).mp mem
  refine ⟨fun i => c i,fun i => (c i).property,?_⟩
  have eq := congrArg D.N.subtype hc.symm
  rw [map_sum] at eq
  refine eq.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Algebra.smul_def,map_mul]
  exact congrArg (fun t : E => t * (b i : E)) (D.compat _)

def model : Model B T E h where
  incl := incl D
  red := D.red
  onto := D.onto
  nil := fun x hx => mem_nilradical.mp (D.ker ▸ (show x ∈ RingHom.ker D.red from hx))
  R := D.R
  contains := fun x => (algebraMap B D.R x).property
  inj := injective D
  frac := fraction D
  N := D.N
  inside := D.sub _ (algebraMap B D.R h).property
  away := away D
  finite := generators D

theorem represent (x : E) : ∃ a s : B, IsUnit (D.red (incl D s)) ∧
    x * D.red (incl D s) = D.red (incl D a) := by
  obtain ⟨n,y,hy,e⟩ := away D x
  obtain ⟨⟨a,s⟩,eq⟩ := IsLocalization.surj D.U (⟨y,hy⟩ : D.R)
  have ey : y * incl D s.val = incl D a := congrArg Subtype.val eq
  have u : IsUnit (incl D s.val) := (IsLocalization.map_units D.R s).map D.R.subtype
  refine ⟨a,h^n*s.val,?_,?_⟩
  · rw [map_mul,map_pow,map_mul,map_pow]
    exact ((unit D).pow n).mul (u.map _)
  · rw [map_mul,map_pow,map_mul,map_pow,← mul_assoc,mul_comm x,e,← map_mul,ey]

theorem reduced (x : B) : D.red (incl D x) = 0 ↔ IsNilpotent x := by
  rw [← RingHom.mem_ker,D.ker,mem_nilradical]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,injective D (by rw [map_pow,hn,map_zero])⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [← map_pow,hn,map_zero]⟩
end
end R6.Stage
