import Standard.Serre
namespace Standard
open R6.SerreSpaces
noncomputable section
variable {X Y W : TopCat.{0}} (f : C(X,Y))

def cochainMap (n : ℕ) : Raw Y n →ₗ[ℚ] Raw X n where
  toFun := pull f
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem pullNormal (n : ℕ) : normalized Y n ≤ (normalized X n).comap (cochainMap f n) := by
  intro z hz u hu
  obtain ⟨i,top,h⟩ := hu
  exact hz _ ⟨i,top,fun t s eq => congrArg f (h t s eq)⟩

theorem pullBoundary (n : ℕ) :
    boundaries Y n ≤ (boundaries X n).comap (cochainMap f n) := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro z ⟨w,hw,rfl⟩
    exact ⟨_,pullNormal f n hw,delta_pull f w⟩

def onCycles (n : ℕ) : cycles Y n →ₗ[ℚ] cycles X n where
  toFun := restrictCycle f
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def induced (n : ℕ) : H Y n →ₗ[ℚ] H X n :=
  (rel Y n).mapQ (rel X n) (onCycles f n) (fun _ hz => pullBoundary f n hz)

theorem induced_cls {n : ℕ} (z : cycles Y n) :
    induced f n (cls z) = cls (restrictCycle f z) := rfl

theorem induced_id (n : ℕ) : induced (ContinuousMap.id X) n = LinearMap.id := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (rel X n).mkQ_surjective v
  rfl

theorem induced_comp (g : C(Y,W)) (n : ℕ) :
    induced (g.comp f) n = (induced f n).comp (induced g n) := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (rel W n).mkQ_surjective v
  rfl

theorem onto_iff : Onto f ↔ ∀ n, Function.Surjective (induced f n) := by
  constructor
  · intro h n v
    obtain ⟨z,rfl⟩ := (rel X n).mkQ_surjective v
    obtain ⟨w,hw⟩ := h n z
    exact ⟨cls w,hw⟩
  · intro h n z
    obtain ⟨v,hv⟩ := h n (cls z)
    obtain ⟨w,rfl⟩ := (rel Y n).mkQ_surjective v
    exact ⟨w,hv⟩

theorem fibreSurjective (cw : CWApprox) (wi : WeakInvariant) (nn : Nonnegative)
    (pos : Positive) (se : SerreWithEdge) (g : Fibration) (x : fibre g)
    (kf : kSpace (fibre g)) (hb : SimplyConnectedSpace g.base)
    (el : elliptic (fibre g)) (ne : euler (fibre g) ≠ 0) (n : ℕ) :
    Function.Surjective (induced (inclusion g) n) :=
  (onto_iff _).mp (restriction cw wi nn pos se g x kf hb el ne) n
end
end Standard
