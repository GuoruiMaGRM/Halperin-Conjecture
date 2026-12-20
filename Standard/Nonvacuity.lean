import Standard.Serre
import ReverseAudit

namespace Standard
noncomputable section
open R6.SerreSpaces Filtration

theorem noZeroGrading {X : TopCat.{0}} (A : Total X) (x : X) : A.G 0 ≠ ⊥ := by
  intro e
  have h : (1 : A.A) ∈ A.G 0 := by
    rw [← Nat.cast_zero (R := ℤ),A.natG]
    exact ⟨_,A.unit⟩
  rw [e] at h
  exact A.unit_nonzero x h

theorem rejectOld : Standard.euler pt ≠ R6.RationalProfile.chi (ReverseAudit.fake.Q pt) := by
  rw [pointEuler,ReverseAudit.fakeEuler]
  decide

def origin {X B : TopCat.{0}} (f : C(X,B)) (x : X) (r : ℕ) : Z f x r 0 0 := by
  refine ⟨(constant X 1).val,?_,?_⟩
  · rintro u _ (h|⟨k,h,_⟩)
    · exact (constant X 1).property.1 u h
    · omega
  · change delta X 0 (constant X 1).val ∈ F f x _ _
    rw [LinearMap.mem_ker.mp (constant X 1).property.2]
    exact zero_mem _

theorem nonzeroPage {X B : TopCat.{0}} (f : C(X,B)) (x : X) (r : ℕ) :
    q f x r 0 0 (origin f x r) ≠ 0 := by
  intro e
  have h := (exactClass f x _).mp e
  rw [N,imageD,sup_bot_eq] at h
  have hu : based x (ContinuousMap.const (Box 0) x) := fun _ _ => rfl
  exact one_ne_zero (topDegree f x (by norm_num) h _ hu : (1 : ℚ) = 0)

theorem rejectEmptyPage {f : Fibration} {x : fibre f} (U : Pages f x) (k : ℕ) :
    (U.P k).V 0 ≠ ⊥ := by
  intro h
  let v := q f.p x.val (k+2) 0 0 (origin f.p x.val (k+2))
  have hv := U.vertical k 0 0 v
  simp only [Nat.cast_zero,sub_zero,h,Submodule.mem_bot] at hv
  exact nonzeroPage f.p x.val (k+2) (U.inject k 0 0 (hv.trans (map_zero _).symm))

def pointMap : Fibration where
  total := pt
  base := pt
  p := ContinuousMap.id _
  b := ()
  lift := fun _ _ h e => ⟨h,e,fun _ => rfl⟩
  totalConn := inferInstanceAs (PathConnectedSpace Unit)
  baseConn := inferInstanceAs (PathConnectedSpace Unit)

abbrev PF := fibre pointMap
def star : PF := ⟨(),rfl⟩
instance pfUnique : Unique PF := ⟨⟨star⟩,fun _ => rfl⟩
namespace ActualFibre
def pointIso : ℚ ≃ₗ[ℚ] H PF 0 := by
  let f : ℚ →ₗ[ℚ] H PF 0 :=
    { toFun := fun a => cls (constant PF a)
      map_add' := by
        intro a b
        change (rel PF 0).mkQ _ = (rel PF 0).mkQ _ + (rel PF 0).mkQ _
        rw [← map_add]
        rfl
      map_smul' := by
        intro a b
        change (rel PF 0).mkQ _ = a • (rel PF 0).mkQ _
        rw [← map_smul]
        rfl }
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a h
    have ha : (constant PF a).val = 0 := (cls_eq_zero _).mp h
    exact congrFun ha (ContinuousMap.const _ star)
  · intro x
    obtain ⟨z,rfl⟩ := (rel PF 0).mkQ_surjective x
    refine ⟨z.val (ContinuousMap.const _ star),?_⟩
    change cls _ = cls z
    congr 1

theorem pointHigher (n : ℕ) : Subsingleton (H PF (n+1)) := by
  have h (x : H PF (n+1)) : x = 0 := by
    obtain ⟨z,rfl⟩ := (rel PF (n+1)).mkQ_surjective x
    have hz : z = 0 := by
      apply Subtype.ext
      funext u
      exact z.property.1 u ⟨Fin.last n, Fin.le_last, fun _ _ _ => Subsingleton.elim _ _⟩
    rw [hz,map_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem pointEuler : euler PF = 1 := by
  unfold euler
  rw [finsum_eq_single _ 0]
  · rw [← pointIso.finrank_eq]
    simp
  · rintro (_|n) h
    · exact (h rfl).elim
    · letI := pointHigher n
      simp [Module.finrank_zero_of_subsingleton]
theorem pointPi (x : PF) (i : ℕ) : Subsingleton (ratPi PF x i) := by
  letI : Subsingleton (Additive (HomotopyGroup.Pi (i+2) PF x)) := by
    change Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin (i+2)) x))
    refine ⟨fun a b => Quotient.inductionOn₂ a b ?_⟩
    intro u v
    rw [show u = v from GenLoop.ext _ _ (fun _ => Subsingleton.elim _ _)]
  unfold ratPi
  infer_instance

theorem pointElliptic : elliptic PF := by
  refine ⟨?_,⟨?_,1,?_⟩,?_⟩
  · change SimplyConnectedSpace PF
    infer_instance
  · rintro (_|i)
    · exact Module.Finite.of_surjective pointIso.toLinearMap pointIso.surjective
    · letI := pointHigher i
      infer_instance
  · rintro (_|i) h
    · omega
    · exact pointHigher i
  · intro x
    refine ⟨?_,0,fun i _ => pointPi x i⟩
    intro i
    letI := pointPi x i
    infer_instance
end ActualFibre

theorem kUnique (X : TopCat.{0}) [Unique X] : kSpace X := by
  haveI : T2Space X := by infer_instance
  refine ⟨inferInstance,fun s h => ?_⟩
  simp

theorem genuineInstance :
    ∃ (f : Fibration) (_x : fibre f), kSpace f.total ∧ kSpace f.base ∧ kSpace (fibre f) ∧
      SimplyConnectedSpace f.total ∧ SimplyConnectedSpace f.base ∧ elliptic (fibre f) ∧
      euler (fibre f) ≠ 0 := by
  letI : Unique pt := inferInstanceAs (Unique Unit)
  have sc : SimplyConnectedSpace pt := inferInstanceAs (SimplyConnectedSpace Unit)
  exact ⟨pointMap,star,kUnique pt,kUnique pt,kUnique PF,sc,sc,ActualFibre.pointElliptic,
    by rw [ActualFibre.pointEuler]; decide⟩

theorem directCollapse : Collapse pointMap.p star.val := by
  intro r i n hr z
  unfold N
  apply le_sup_left (a := F pointMap.p star.val (((i+r:ℕ):ℤ)+1) (n+1))
  intro u _ _
  change (∑ j : Fin (n+1), (-1:ℚ)^j.val * (z.val (u.comp (face j 1)) -
    z.val (u.comp (face j 0)))) = 0
  apply Finset.sum_eq_zero
  intro j _
  rw [show u.comp (face j 1) = u.comp (face j 0) from rfl, sub_self,mul_zero]
end
end Standard
