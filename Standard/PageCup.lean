import Standard.CubicalRule
noncomputable section
namespace Standard
namespace Filtration
variable {X B : TopCat.{0}} {p : C(X,B)} {x : X}
  {m n k i j l r : ℕ}

theorem ruleAt (a : Raw X m) (b : Raw X n) (k : ℕ) :
    delta X k (prodAt a b k) =
    prodAt (delta X m a) b (k+1) + (-1:ℚ)^m • prodAt a (delta X n b) (k+1) :=
  funext fun u => (Shuffle.globalRule a b u).symm

theorem level {a : Raw X m} {b : Raw X n} {u v w : ℤ}
    (ha : a ∈ F p x u m) (hb : b ∈ F p x v n) (h : k = m+n) (e : w = u+v) :
    prodAt a b k ∈ F p x w k := by
  subst k w
  rw [prodCup]
  exact cupFiltered ha hb

theorem addL (a c : Raw X m) (b : Raw X n) (k : ℕ) :
    prodAt (a+c) b k = prodAt a b k + prodAt c b k := by
  funext u
  simp only [prodAt,Shuffle.star,Shuffle.term,Shuffle.ev,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem addR (a : Raw X m) (b c : Raw X n) (k : ℕ) :
    prodAt a (b+c) k = prodAt a b k + prodAt a c k := by
  funext u
  simp only [prodAt,Shuffle.star,Shuffle.term,Shuffle.ev,Pi.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem smulL (c : ℚ) (a : Raw X m) (b : Raw X n) (k : ℕ) :
    prodAt (c • a) b k = c • prodAt a b k := by
  funext u
  simp only [prodAt,Shuffle.star,Shuffle.term,Shuffle.ev,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

theorem smulR (c : ℚ) (a : Raw X m) (b : Raw X n) (k : ℕ) :
    prodAt a (c • b) k = c • prodAt a b k := by
  funext u
  simp only [prodAt,Shuffle.star,Shuffle.term,Shuffle.ev,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> ring

def times (a : Z p x r i m) (b : Z p x r j n) : Z p x r (i+j) (m+n) := by
  refine ⟨prodAt a.val b.val (m+n),level a.property.1 b.property.1 rfl (by omega),?_⟩
  change delta X (m+n) _ ∈ F p x _ _
  rw [ruleAt]
  exact Submodule.add_mem _ (level (u := ↑(i+r)) a.property.2 b.property.1 (by omega) (by omega))
    (Submodule.smul_mem _ _ (level (v := ↑(j+r)) a.property.1 b.property.2 (by omega) (by omega)))

theorem low {z : Raw X k} (hz : z ∈ F p x ((l:ℤ)+1) k) :
    z ∈ N p x r l k := le_sup_left (a := F p x ((l:ℤ)+1) k) hz

theorem exactD {z : Raw X k} (hz : z ∈ F p x ((l:ℤ)-r+1) k) :
    delta X k z ∈ N p x r l (k+1) := by
  unfold N
  rw [imageD]
  exact le_sup_right (b := (F p x ((l:ℤ)-r+1) k).map (delta X k)) ⟨z,hz,rfl⟩

theorem leftNull {a : Raw X m} (ha : a ∈ N p x r i m) (b : Z p x r j n) :
    prodAt a b.val (m+n) ∈ N p x r (i+j) (m+n) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp ha
  rw [addL]
  refine Submodule.add_mem _ (low (level hu b.property.1 rfl (by omega))) ?_
  cases m with
  | zero =>
    have e : v = 0 := hv
    rw [e]
    exact low (level ((F p x ((i:ℤ)+1) 0).zero_mem) b.property.1 rfl (by omega))
  | succ m =>
    obtain ⟨a,ha0,rfl⟩ := hv
    have e := exactD (p := p) (x := x) (l := i+j) (r := r)
      (level (u := (i:ℤ)-r+1) ha0 b.property.1 rfl (by omega))
    rw [ruleAt] at e
    rw [Nat.succ_add]
    exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _
      (low (level (u := (i:ℤ)-r+1) ha0 (v := ↑(j+r)) b.property.2 (by omega) (by omega))))).mp e

theorem rightNull (a : Z p x r i m) {b : Raw X n} (hb : b ∈ N p x r j n) :
    prodAt a.val b (m+n) ∈ N p x r (i+j) (m+n) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hb
  rw [addR]
  refine Submodule.add_mem _ (low (level a.property.1 hu rfl (by omega))) ?_
  cases n with
  | zero =>
    have e : v = 0 := hv
    rw [e]
    exact low (level a.property.1 ((F p x ((j:ℤ)+1) 0).zero_mem) rfl (by omega))
  | succ n =>
    obtain ⟨b,hb0,rfl⟩ := hv
    have e := exactD (p := p) (x := x) (l := i+j) (r := r)
      (level (v := (j:ℤ)-r+1) a.property.1 hb0 rfl (by omega))
    rw [ruleAt] at e
    have u := (Submodule.add_mem_iff_right (N p x r (i+j) (m+n+1))
      (low (level (v := (j:ℤ)-r+1) (u := ↑(i+r)) a.property.2 hb0 (by omega) (by omega)))).mp e
    exact (Submodule.smul_mem_iff _ (show (-1:ℚ)^m ≠ 0 by simp)).mp u

def rawMul (p : C(X,B)) (x : X) (r i j m n : ℕ) :
    Z p x r i m →ₗ[ℚ] Z p x r j n →ₗ[ℚ] E p x r (i+j) (m+n) :=
  LinearMap.mk₂ ℚ (fun a b => q p x _ _ _ (times a b))
    (fun a c b => by rw [← map_add]; exact congrArg _ (Subtype.ext (addL a.val c.val b.val _)))
    (fun u a b => by rw [← map_smul]; exact congrArg _ (Subtype.ext (smulL u a.val b.val _)))
    (fun a b c => by rw [← map_add]; exact congrArg _ (Subtype.ext (addR a.val b.val c.val _)))
    (fun u a b => by rw [← map_smul]; exact congrArg _ (Subtype.ext (smulR u a.val b.val _)))

def halfMul (p : C(X,B)) (x : X) (r i j m n : ℕ) :=
  (relations p x r i m).liftQ (rawMul p x r i j m n) (by
    intro a ha
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro b
    exact (exactClass p x (times a b)).mpr (leftNull ha b))

def mul (p : C(X,B)) (x : X) (r i j m n : ℕ) :
    E p x r i m →ₗ[ℚ] E p x r j n →ₗ[ℚ] E p x r (i+j) (m+n) :=
  ((relations p x r j n).liftQ (halfMul p x r i j m n).flip (by
    intro b hb
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := (relations p x r i m).mkQ_surjective v
    exact (exactClass p x (times a b)).mpr (rightNull a hb))).flip

theorem mulClass (a : Z p x r i m) (b : Z p x r j n) :
    mul p x r i j m n (q p x _ _ _ a) (q p x _ _ _ b) =
      q p x _ _ _ (times a b) := rfl

theorem timesCup (a : Z p x r i m) (b : Z p x r j n) :
    (times a b).val = cup a.val b.val := prodCup _ _

variable {V : Type} [AddCommGroup V] [Module ℚ V]
theorem place (put : ∀ i n, E p x r i n →ₗ[ℚ] V)
    (a : Raw X m) (b : Raw X n) (z : Z p x r i k)
    (w : Z p x r j l) (hi : i = j) (hk : k = l)
    (hz : z.val = prodAt a b k) (hw : w.val = prodAt a b l) :
    put i k (q p x _ _ _ z) = put j l (q p x _ _ _ w) := by
  subst j l
  rw [show z = w from Subtype.ext (hz.trans hw.symm)]

theorem pageRule (put : ∀ i n, E p x r i n →ₗ[ℚ] V) (hr : 2 ≤ r)
    (a : E p x r i m) (b : E p x r j n) :
    put (i+j+r) (m+n+1) (d (canonical p x) r _ _ hr (mul p x _ _ _ _ _ a b)) =
    put (i+r+j) (m+1+n) (mul p x _ _ _ _ _ (d (canonical p x) r i m hr a) b) +
    (-1 : ℚ)^m • put (i+(j+r)) (m+(n+1))
      (mul p x _ _ _ _ _ a (d (canonical p x) r j n hr b)) := by
  obtain ⟨a,rfl⟩ := (relations p x r i m).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (relations p x r j n).mkQ_surjective b
  let da := onCycles (canonical p x) r i m hr a
  let db := onCycles (canonical p x) r j n hr b
  let z := onCycles (canonical p x) r (i+j) (m+n) hr (times a b)
  have aux : ∀ {a₁ a₂ b₁ b₂ t u : ℕ} (c : Z p x r a₁ b₁) (e : Z p x r a₂ b₂),
      t = a₁+a₂ → u = b₁+b₂ → ∃ y : Z p x r t u, y.val = prodAt c.val e.val u := by
    intro a₁ a₂ b₁ b₂ t u c e ht hu
    subst t u
    exact ⟨times c e,rfl⟩
  obtain ⟨y,hy⟩ := aux (t := i+j+r) (u := m+n+1) da b (by omega) (by omega)
  obtain ⟨w,hw⟩ := aux (t := i+j+r) (u := m+n+1) a db (by omega) (by omega)
  change put _ _ (q p x _ _ _ z) =
    put _ _ (q p x _ _ _ (times da b)) + (-1:ℚ)^m • put _ _ (q p x _ _ _ (times a db))
  have eq : z = y + (-1:ℚ)^m • w := by
    apply Subtype.ext
    change delta X (m+n) (prodAt a.val b.val (m+n)) = y.val + (-1:ℚ)^m • w.val
    rw [hy,hw,ruleAt]
    rfl
  rw [eq,map_add,map_smul,map_add,map_smul,
    place put da.val b.val y (times da b) (by omega) (by omega) hy rfl,
    place put a.val db.val w (times a db) (by omega) (by omega) hw rfl]
end Filtration
end Standard
