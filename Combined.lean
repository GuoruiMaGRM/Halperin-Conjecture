import ReducedFibre
namespace R6.Combined
open TwoStep
noncomputable section
variable {B : Type} [CommRing B] {h : B} (D : Pair B h)
def W := D.U ⊔ Submonoid.powers h
theorem units (s : W D) : IsUnit (incl D s.val) := by
  obtain ⟨s,hs⟩ := s
  obtain ⟨x,hx,y,hy,rfl⟩ := Submonoid.mem_sup.mp hs
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
  have u : IsUnit (incl D h) :=
    IsLocalization.Away.algebraMap_isUnit (S:=D.T) (algebraMap B D.R h)
  change IsUnit (incl D (x*h^n))
  rw [map_mul,map_pow]
  exact ((IsLocalization.map_units D.R (⟨x,hx⟩ : D.U)).map D.R.subtype).mul (u.pow _)

theorem repr (x : D.T) : ∃ a : B, ∃ s : W D, x * incl D s.val = incl D a := by
  obtain ⟨n,y,e⟩ := IsLocalization.Away.surj (algebraMap B D.R h) x
  obtain ⟨⟨a,s⟩,q⟩ := IsLocalization.surj D.U y
  have mem : s.val * h^n ∈ W D :=
    Submonoid.mem_sup.mpr ⟨_,s.property,_,⟨n,rfl⟩,rfl⟩
  refine ⟨a,⟨_,mem⟩,?_⟩
  change x * incl D (s.val * h^n) = _
  change x * incl D h ^ n = (y:D.T) at e
  rw [map_mul,map_pow,mul_comm (incl D s.val),← mul_assoc,e]
  exact congrArg Subtype.val q

theorem combined :
    letI : Algebra B D.T := (incl D).toAlgebra
    IsLocalization (W D) D.T := by
  letI : Algebra B D.T := (incl D).toAlgebra
  exact { map_units' := units D
          surj' := fun x => by obtain ⟨a,s,e⟩ := repr D x; exact ⟨(a,s),e⟩
          exists_of_eq := fun {_ _} e => ⟨1,by rw [faithful D e]⟩ }

def reducedMap : (B ⧸ nilradical B) →+* D.E :=
  Ideal.Quotient.lift _ ((red D).comp (incl D))
    (fun x hx => (kernel D x).mpr (mem_nilradical.mp hx))

theorem reducedInjective : Function.Injective (reducedMap D) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  intro e
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ((kernel D a).mp e))

def Wred := (W D).map (Ideal.Quotient.mk (nilradical B))

theorem reduction :
    letI : Algebra (B ⧸ nilradical B) D.E := (reducedMap D).toAlgebra
    IsLocalization (Wred D) D.E := by
  letI : Algebra (B ⧸ nilradical B) D.E := (reducedMap D).toAlgebra
  constructor
  · rintro ⟨_,s,hs,rfl⟩
    exact (units D ⟨s,hs⟩).map (red D)
  · intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a,s,e⟩ := repr D x
    refine ⟨(Ideal.Quotient.mk _ a,⟨Ideal.Quotient.mk _ s.val,⟨_,s.property,rfl⟩⟩),?_⟩
    exact (map_mul (red D) x (incl D s.val)).symm.trans (congrArg (red D) e)
  · intro a b eq
    exact ⟨1,by rw [reducedInjective D eq]⟩

def equivalence : Localization (Wred D) ≃+* D.E :=
  letI : Algebra (B ⧸ nilradical B) D.E := (reducedMap D).toAlgebra
  letI := reduction D
  (IsLocalization.algEquiv (Wred D) _ D.E).toRingEquiv
end
end R6.Combined
