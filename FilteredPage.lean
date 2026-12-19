import Mathlib.LinearAlgebra.Quotient.Basic
namespace R6.FilteredPage
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]

structure Data (k C : Type) [Field k] [AddCommGroup C] [Module k C] where
  D : C →ₗ[k] C
  sq : ∀ x, D (D x) = 0
  F : ℤ → Submodule k C
  anti : Antitone F
  full : F 0 = ⊤
  preserves : ∀ i x, x ∈ F i → D x ∈ F i

variable (S : Data k C) (r p : ℤ)

def Z : Submodule k C := S.F p ⊓ (S.F (p+r)).comap S.D

def N : Submodule k C := S.F (p+1) ⊔ (S.F (p-r+1)).map S.D

def rel : Submodule k (Z S r p) := (N S r p).comap (Z S r p).subtype

abbrev E := (Z S r p) ⧸ rel S r p

def cl := (rel S r p).mkQ

theorem onto : Function.Surjective (cl S r p) := (rel S r p).mkQ_surjective

theorem trivial (x : Z S r p) : cl S r p x = 0 ↔
    ∃ y ∈ S.F (p-r+1), x.val - S.D y ∈ S.F (p+1) := by
  change Submodule.Quotient.mk x = (0 : E S r p) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  change x.val ∈ S.F (p+1) ⊔ (S.F (p-r+1)).map S.D ↔ _
  constructor
  · intro h
    obtain ⟨u,hu,_,⟨y,hy,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    exact ⟨y,hy,by rw [← he,add_sub_cancel_right]; exact hu⟩
  · rintro ⟨y,hy,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

variable {r p} {q : ℤ} (h : q = p+r)
include h in
theorem cycle (x : Z S r p) : S.D x.val ∈ Z S r q := by
  refine ⟨h.symm ▸ x.property.2,?_⟩
  change S.D (S.D x.val) ∈ S.F (q+r)
  rw [S.sq]
  exact zero_mem _

def onZ (h : q = p+r) : Z S r p →ₗ[k] Z S r q :=
  (S.D.comp (Z S r p).subtype).codRestrict _ (cycle S h)

include h in
theorem well : rel S r p ≤ (rel S r q).comap (onZ S h) := by
  intro x hx
  have hx' : cl S r p x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  obtain ⟨y,_,hy⟩ := (trivial S r p x).mp hx'
  change S.D x.val ∈ S.F (q+1) ⊔ (S.F (q-r+1)).map S.D
  apply le_sup_right (a := S.F (q+1))
  exact ⟨_,by rw [show q-r+1 = p+1 by omega]; exact hy,by rw [map_sub,S.sq,sub_zero]⟩

def d (h : q = p+r) : E S r p →ₗ[k] E S r q :=
  (rel S r p).mapQ _ (onZ S h) (well S h)

theorem apply_d (h : q = p+r) (x : Z S r p) :
    d S h (cl S r p x) = cl S r q (onZ S h x) := rfl

theorem square {t : ℤ} (h : q = p+r) (g : t = q+r) (x : E S r p) :
    d S g (d S h x) = 0 := by
  obtain ⟨z,rfl⟩ := onto S r p x
  rw [apply_d,apply_d,show onZ S g (onZ S h z) = 0 from Subtype.ext (S.sq _),map_zero]
end
end R6.FilteredPage
