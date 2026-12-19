import FilteredPage
import Mathlib.LinearAlgebra.Isomorphisms
namespace R6.FilteredPassage
open FilteredPage
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]
    (S : Data k C) (r p : ℤ)

abbrev outD := d S (show p+r = p+r from rfl)
abbrev inD := d S (show p = p-r+r from (sub_add_cancel p r).symm)
abbrev K := LinearMap.ker (outD S r p)
def B := (LinearMap.range (inD S r p)).comap (K S r p).subtype
abbrev H := K S r p ⧸ B S r p

theorem complex (x : E S r (p-r)) : outD S r p (inD S r p x) = 0 :=
  square S _ _ x

def forget : Z S (r+1) p →ₗ[k] Z S r p :=
  (Z S (r+1) p).subtype.codRestrict _ fun x =>
    ⟨x.property.1,S.anti (show p+r ≤ p+(r+1) by omega) x.property.2⟩

theorem lands (x : Z S (r+1) p) : cl S r p (forget S r p x) ∈ K S r p := by
  rw [LinearMap.mem_ker]
  apply (FilteredPage.trivial S r (p+r) (onZ S rfl (forget S r p x))).mpr
  refine ⟨0,zero_mem _,?_⟩
  rw [map_zero,sub_zero,add_assoc]
  exact x.property.2

def toK : Z S (r+1) p →ₗ[k] K S r p :=
  ((cl S r p).comp (forget S r p)).codRestrict _ (lands S r p)

theorem ontoK : Function.Surjective (toK S r p) := by
  rintro ⟨c,hc⟩
  obtain ⟨x,rfl⟩ := onto S r p c
  obtain ⟨y,hy,he⟩ := (FilteredPage.trivial S r (p+r) (onZ S rfl x)).mp (LinearMap.mem_ker.mp hc)
  rw [add_sub_cancel_right] at hy
  change S.D x.val - S.D y ∈ S.F (p+r+1) at he
  let z : Z S (r+1) p := ⟨x.val-y, (S.F p).sub_mem x.property.1
    (S.anti (show p ≤ p+1 by omega) hy),by
      change S.D (x.val-y) ∈ S.F (p+(r+1))
      rw [map_sub,← add_assoc]
      exact he⟩
  refine ⟨z,Subtype.ext ?_⟩
  change cl S r p (forget S r p z) = cl S r p x
  symm
  rw [← sub_eq_zero,← map_sub,FilteredPage.trivial]
  refine ⟨0,zero_mem _,?_⟩
  change x.val - (x.val-y) - S.D 0 ∈ S.F (p+1)
  rwa [map_zero,sub_zero,sub_sub_cancel]

def toH := (B S r p).mkQ.comp (toK S r p)

theorem kernel : LinearMap.ker (toH S r p) = rel S (r+1) p := by
  apply le_antisymm
  · intro x hx
    have h : toK S r p x ∈ B S r p := (Submodule.Quotient.mk_eq_zero _).mp
      (LinearMap.mem_ker.mp hx)
    obtain ⟨u,hu⟩ := LinearMap.mem_range.mp h
    obtain ⟨v,rfl⟩ := onto S r (p-r) u
    change cl S r p (onZ S (sub_add_cancel p r).symm v) =
      cl S r p (forget S r p x) at hu
    have hh := sub_eq_zero.mpr hu.symm
    rw [← map_sub,FilteredPage.trivial] at hh
    obtain ⟨y,hy,he⟩ := hh
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (FilteredPage.trivial S (r+1) p x).mpr
    rw [show p-(r+1)+1 = p-r by omega]
    refine ⟨v.val+y,(S.F (p-r)).add_mem v.property.1
      (S.anti (show p-r ≤ p-r+1 by omega) hy),?_⟩
    rw [map_add,← sub_sub]
    exact he
  · intro x hx
    have h : cl S (r+1) p x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    obtain ⟨y,hy,he⟩ := (FilteredPage.trivial S (r+1) p x).mp h
    rw [show p-(r+1)+1 = p-r by omega] at hy
    have dy : S.D y ∈ S.F p := by
      have t := (S.F p).sub_mem x.property.1 (S.anti (show p ≤ p+1 by omega) he)
      rwa [sub_sub_cancel] at t
    let v : Z S r (p-r) := ⟨y,hy,by rw [sub_add_cancel]; exact dy⟩
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change ∃ u, inD S r p u = cl S r p (forget S r p x)
    refine ⟨cl S r (p-r) v,?_⟩
    symm
    rw [inD,apply_d,← sub_eq_zero,← map_sub,FilteredPage.trivial]
    refine ⟨0,zero_mem _,?_⟩
    rw [map_zero,sub_zero]
    exact he

def equiv : E S (r+1) p ≃ₗ[k] H S r p :=
  (Submodule.quotEquivOfEq _ _ (kernel S r p).symm).trans
    ((toH S r p).quotKerEquivOfSurjective
      ((B S r p).mkQ_surjective.comp (ontoK S r p)))

def passage := (equiv S r p).symm.toLinearMap.comp (B S r p).mkQ

theorem surj : Function.Surjective (passage S r p) :=
  (equiv S r p).symm.surjective.comp (B S r p).mkQ_surjective

theorem boundary (z : K S r p) : passage S r p z = 0 ↔ ∃ y, inD S r p y = z.val := by
  change (equiv S r p).symm ((B S r p).mkQ z) = 0 ↔ _
  rw [map_eq_zero_iff _ (equiv S r p).symm.injective,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  rfl

theorem representative (x : Z S (r+1) p) :
    passage S r p (toK S r p x) = cl S (r+1) p x := by
  exact (equiv S r p).symm_apply_apply (cl S (r+1) p x)
end
end R6.FilteredPassage
