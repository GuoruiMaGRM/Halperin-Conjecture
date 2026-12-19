import Stage
import Conormal
namespace R6.Reduction
open MvPolynomial PowerTransfer Conormal
noncomputable section
variable {k σ T E : Type} [Field k] [CommRing T] [CommRing E]
local notation "S" => MvPolynomial σ k
variable {P : List (MvPolynomial σ k)} {a : MvPolynomial σ k}
variable (D : Stage.Rings (MvPolynomial σ k ⧸ Ideal.ofList P) T E (Ideal.Quotient.mk (Ideal.ofList P) a))

theorem kernel (x : S) : image (Stage.model D) x = 0 ↔ x ∈ (Ideal.ofList P).radical := by
  change D.red (Stage.incl D (Ideal.Quotient.mk _ x)) = 0 ↔ _
  rw [Stage.reduced]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_pow,hn])⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩

theorem fractions (x : E) : ∃ b s : S, IsUnit (image (Stage.model D) s) ∧
    x * image (Stage.model D) s = image (Stage.model D) b := by
  obtain ⟨b,s,u,e⟩ := Stage.represent D x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨b,s,u,e⟩

theorem row [Algebra k E] {H : Set S} (gen : Ideal.span H = (Ideal.ofList P).radical)
    (base : ∀ c : k, image (Stage.model D) (algebraMap k S c) = algebraMap k E c)
    (b : S) (ex : Expansion (Stage.model D) b) : ReducedRow.RedRow (Stage.model D) H b := by
  let Q := S ⧸ Ideal.span H
  let f : Q →+* E := Ideal.Quotient.lift (Ideal.span H) (image (Stage.model D))
    (fun x hx => (kernel D x).mpr (gen ▸ hx))
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    intro e
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [gen]; exact (kernel D x).mp e)
  letI : Algebra Q E := f.toAlgebra
  let W : Submonoid Q := (IsUnit.submonoid E).comap f
  letI : IsLocalization W E :=
    { map_units' := fun y => y.property
      surj' := fun z => by
        obtain ⟨x,s,u,e⟩ := fractions D z
        exact ⟨(Ideal.Quotient.mk _ x,⟨Ideal.Quotient.mk _ s,u⟩),e⟩
      exists_of_eq := fun {_ _} e => ⟨1,by rw [inj e]⟩ }
  exact rowOfExpansion (Stage.model D) H W (fun _ => rfl) base b ex
end
end R6.Reduction
