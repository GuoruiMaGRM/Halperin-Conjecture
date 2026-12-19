import Standard.PageCup
noncomputable section
namespace Standard
namespace Filtration
variable {X B : TopCat.{0}} {p : C(X,B)} {x : X} {i j m n r : ℕ}

def ZeroAt (p : C(X,B)) (x : X) (r : ℕ) :=
  ∀ i n (z : Z p x r i n), delta X n z.val ∈ N p x r (i+r) (n+1)

theorem cycleIncl : Z p x (r+1) i n ≤ Z p x r i n := by
  intro z hz
  exact ⟨hz.1,decreasing p x (show (↑(i+r : ℕ) : ℤ) ≤ ↑(i+(r+1) : ℕ) by omega) _ hz.2⟩

theorem relIncl : N p x r i n ≤ N p x (r+1) i n := by
  unfold N
  apply sup_le_sup_left
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [imageD,imageD]
    exact Submodule.map_mono (decreasing p x (by omega) _)

theorem relBack (h : ZeroAt p x r) (z : Z p x (r+1) i n)
    (hz : z.val ∈ N p x (r+1) i n) : z.val ∈ N p x r i n := by
  obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hz
  rw [← e]
  refine Submodule.add_mem _ (low hu) ?_
  cases n with
  | zero => exact (show v = 0 from hv) ▸ (N p x r i 0).zero_mem
  | succ n =>
    obtain ⟨w,hw,rfl⟩ := hv
    by_cases hi : r ≤ i
    · have hw' : w ∈ Z p x r (i-r) n := by
        refine ⟨decreasing p x (show (↑(i-r : ℕ):ℤ) ≤ (i:ℤ)-↑(r+1:ℕ)+1 by omega) _ hw,?_⟩
        change delta X n w ∈ F p x (↑(i-r+r : ℕ)) (n+1)
        rw [Nat.sub_add_cancel hi,eq_sub_iff_add_eq'.mpr e]
        exact Submodule.sub_mem _ z.property.1
          (decreasing p x (show (i:ℤ) ≤ i+1 by omega) _ hu)
      have c := h (i-r) n ⟨w,hw'⟩
      rw [Nat.sub_add_cancel hi] at c
      exact c
    · apply exactD
      intro t ht d
      apply hw t ht
      rcases d with d|⟨k,hk,_⟩
      · exact .inl d
      · omega

def back (h : ZeroAt p x r) (i n : ℕ) : E p x (r+1) i n →ₗ[ℚ] E p x r i n :=
  (relations p x (r+1) i n).mapQ _ (Submodule.inclusion cycleIncl)
    (fun z hz => relBack h z hz)

theorem backInject (h : ZeroAt p x r) (i n : ℕ) : Function.Injective (back h i n) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨z,rfl⟩ := (relations p x (r+1) i n).mkQ_surjective v
  exact (exactClass p x z).mpr (relIncl ((exactClass p x (Submodule.inclusion cycleIncl z)).mp hv))

theorem backOnto (h : ZeroAt p x r) (i n : ℕ) : Function.Surjective (back h i n) := by
  intro v
  obtain ⟨z,rfl⟩ := (relations p x r i n).mkQ_surjective v
  obtain ⟨y,hy,dy⟩ := (correction r i n z.val).mp (h i n z)
  have w : z.val-y ∈ Z p x (r+1) i n := by
    refine ⟨Submodule.sub_mem _ z.property.1
      (decreasing p x (show (i:ℤ) ≤ i+1 by omega) _ hy),?_⟩
    exact decreasing p x (show (↑(i+(r+1):ℕ):ℤ) ≤ (i:ℤ)+r+1 by omega) _ dy
  let c : Z p x (r+1) i n := ⟨_,w⟩
  refine ⟨q p x _ _ _ c,?_⟩
  change q p x r i n (Submodule.inclusion cycleIncl c) = q p x r i n z
  rw [eq_comm,← sub_eq_zero,← map_sub]
  apply (exactClass p x _).mpr
  change z.val-(z.val-y) ∈ N p x r i n
  rw [sub_sub_cancel]
  exact low hy

def previous (h : ZeroAt p x r) (i n : ℕ) : E p x (r+1) i n ≃ₗ[ℚ] E p x r i n :=
  LinearEquiv.ofBijective (back h i n) ⟨backInject h i n,backOnto h i n⟩

theorem backMul (h : ZeroAt p x r) (a : E p x (r+1) i m) (b : E p x (r+1) j n) :
    previous h _ _ (mul p x _ _ _ _ _ a b) =
    mul p x _ _ _ _ _ (previous h _ _ a) (previous h _ _ b) := by
  obtain ⟨a,rfl⟩ := (relations p x (r+1) i m).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (relations p x (r+1) j n).mkQ_surjective b
  rfl
end Filtration
end Standard
