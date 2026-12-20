import Standard.Cubes
import SerreSpaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Serre (1951), Chapter II, §2, p. 443. We derive the finite-polyhedron
lifting condition from cube lifting. The faces listed in K generate the
simplicial complex, so their subsets need not be listed separately. -/
open Standard R6.SerreSpaces
noncomputable section
namespace Standard
namespace SerreLifting
local notation "I" => unitInterval
variable {n : ℕ} {E B : TopCat.{0}} {p : C(E,B)}

theorem onto (f : Fibration) : Function.Surjective f.p := by
  intro b
  obtain ⟨a⟩ := f.totalConn.nonempty
  obtain ⟨γ⟩ := f.baseConn.joined (f.p a) b
  obtain ⟨g,_,eg⟩ := f.lift 0 (ContinuousMap.const _ a)
    ⟨fun z => γ z.2,γ.continuous.comp continuous_snd⟩ (fun _ => γ.source)
  exact ⟨g (Fin.elim0,1),(eg _).trans γ.target⟩

abbrev Space (K : Finset (Finset (Fin n))) :=
  {x : Box n // (∑ i, (x i : ℝ)) = 1 ∧ ∃ s ∈ K, ∀ i ∉ s, (x i : ℝ) = 0}


variable {K : Finset (Finset (Fin n))}

/-- Cut down the other coordinates until they fit into one face containing v.
The common cutoff is continuous even when the minimizing face changes. -/
theorem chart (v : Fin n) (hv : ∃ s ∈ K, v ∈ s) {c : ℝ} (hc : 0 < c) :
    ∃ r : C(Box n, Space K), ∀ x : Space K, c ≤ (x.val v : ℝ) → r x.val = x := by
  let L := K.filter (fun s => v ∈ s)
  have hL : L.Nonempty := by
    obtain ⟨s,hs,vs⟩ := hv
    exact ⟨s,Finset.mem_filter.mpr ⟨hs,vs⟩⟩
  let f (s : Finset (Fin n)) (x : Box n) := ∑ i ∈ sᶜ, (x i : ℝ)
  let d (x : Box n) := L.inf' hL (fun s => f s x)
  have dc : Continuous d := by
    have h : Continuous (L.inf' hL f) := Continuous.finset_inf' hL fun s _ =>
      continuous_finset_sum _ fun i _ => continuous_subtype_val.comp (continuous_apply i)
    convert h using 1
    funext x
    exact (Finset.inf'_apply _ _ _).symm
  let z (i : Fin n) (x : Box n) :=
    if i = v then max c (x i : ℝ) else max 0 ((x i : ℝ) - d x)
  have zc (i) : Continuous (z i) := by
    have h : Continuous (fun x : Box n => (x i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    by_cases e : i = v
    · simp only [z,if_pos e]
      exact continuous_const.max h
    · simp only [z,if_neg e]
      exact continuous_const.max (h.sub dc)
  have zn (x i) : 0 ≤ z i x := by
    unfold z
    split
    · exact hc.le.trans (le_max_left _ _)
    · exact le_max_left _ _
  let w (x) := ∑ i, z i x
  have zw (x i) : z i x ≤ w x := Finset.single_le_sum (fun j _ => zn x j) (Finset.mem_univ i)
  have wp (x) : 0 < w x := lt_of_lt_of_le
    (show 0 < z v x by simpa only [z,if_pos rfl] using hc.trans_le (le_max_left c (x v : ℝ))) (zw x v)
  have wc : Continuous w := continuous_finset_sum _ fun i _ => zc i
  let q (x : Box n) (i : Fin n) : I := ⟨z i x / w x,div_nonneg (zn x i) (wp x).le,
    (div_le_one (wp x)).mpr (zw x i)⟩
  have qc : Continuous q := continuous_pi fun i =>
    ((zc i).div₀ wc fun x => (wp x).ne').subtype_mk _
  have mem (x) : (∑ i, (q x i : ℝ)) = 1 ∧ ∃ s ∈ K, ∀ i ∉ s, (q x i : ℝ) = 0 := by
    constructor
    · change (∑ i, z i x / w x) = 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← div_eq_mul_inv]
      exact div_self (wp x).ne'
    obtain ⟨s,hs,es⟩ := Finset.exists_mem_eq_inf' hL (fun s => f s x)
    obtain ⟨sk,vs⟩ := Finset.mem_filter.mp hs
    refine ⟨s,sk,?_⟩
    intro i hi
    have ie : i ≠ v := fun e => hi (e.symm ▸ vs)
    have le : (x i : ℝ) ≤ d x := by
      unfold d
      rw [es]
      exact Finset.single_le_sum (f := fun j => (x j : ℝ)) (fun j _ => (x j).2.1)
        (Finset.mem_compl.mpr hi)
    change z i x / w x = 0
    simp only [z,if_neg ie,max_eq_left (sub_nonpos.mpr le),zero_div]
  refine ⟨⟨fun x => ⟨q x,mem x⟩,qc.subtype_mk _⟩,?_⟩
  intro x ge
  obtain ⟨sum,s,hs,supp⟩ := x.property
  have vs : v ∈ s := by
    apply Classical.byContradiction
    intro h
    exact (hc.trans_le ge).ne (supp v h).symm
  have dz : d x.val = 0 := by
    apply le_antisymm
    · apply le_trans (Finset.inf'_le (fun t => f t x.val) (show s ∈ L from Finset.mem_filter.mpr ⟨hs,vs⟩))
      exact le_of_eq (Finset.sum_eq_zero (fun i hi => supp i (Finset.mem_compl.mp hi)))
    · exact Finset.le_inf' hL _ fun t _ => Finset.sum_nonneg fun i _ => (x.val i).2.1
  have eq (i) : z i x.val = (x.val i : ℝ) := by
    by_cases e : i = v
    · subst i
      simp only [z,if_pos rfl,max_eq_right ge]
    · simp only [z,if_neg e,dz,sub_zero,max_eq_right (x.val i).2.1]
  apply Subtype.ext
  change q x.val = x.val
  funext i
  apply Subtype.ext
  change z i x.val / w x.val = _
  simp only [w,eq,sum,div_one]

def HLP (p : C(E,B)) (D : Type) [TopologicalSpace D] : Prop :=
  ∀ (u : C(D,E)) (H : C(D × I,B)), (∀ x, H (x,0) = p (u x)) →
    ∃ g : C(D × I,E), (∀ x, g (x,0) = u x) ∧ ∀ z, p (g z) = H z

theorem retract {D A : Type} [TopologicalSpace D] [TopologicalSpace A]
    (hp : HLP p D) (r : C(D,A)) (j : C(A,D)) (hj : ∀ x, r (j x) = x) : HLP p A := by
  intro u H h
  obtain ⟨g,ini,pr⟩ := hp (u.comp r) (H.comp (r.prodMap (ContinuousMap.id I))) (fun x => h (r x))
  refine ⟨g.comp (j.prodMap (ContinuousMap.id I)),?_,?_⟩
  · intro x
    exact (ini (j x)).trans (congrArg u (hj x))
  rintro ⟨x,s⟩
  exact (pr (j x,s)).trans (congrArg (fun y => H (y,s)) (hj x))

theorem prism (hp : CubeLifting p) (n : ℕ) : HLP p (Box n × I) := by
  let r : C(Box (n+1),Box n × I) := ⟨fun x => (fun i => x i.succ,x 0),
    (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)⟩
  let j : C(Box n × I,Box (n+1)) := ⟨fun x => Fin.cons (α := fun _ => I) x.2 x.1,
    Continuous.finCons (π := fun _ => I) continuous_snd continuous_fst⟩
  apply retract (p:=p) (D:=Box (n+1)) (hp (n+1)) r j
  intro x
  exact Prod.ext (funext fun i => Fin.cons_succ (α := fun _ => I) x.2 x.1 i)
    (Fin.cons_zero (α := fun _ => I) x.2 x.1)

def bump (c : ℝ) (y : ℝ) : I :=
  ⟨min 1 (max 0 ((y-c)/c)), le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem bumpZero {c y : ℝ} (hc : 0 < c) (h : y ≤ c) : bump c y = 0 := by
  apply Subtype.ext
  change min 1 (max 0 ((y-c)/c)) = (0 : ℝ)
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hc.le), min_eq_right zero_le_one]

theorem bumpOne {c y : ℝ} (hc : 0 < c) (h : 2*c ≤ y) : bump c y = 1 := by
  apply Subtype.ext
  change min 1 (max 0 ((y-c)/c)) = (1 : ℝ)
  exact min_eq_left (le_trans ((le_div_iff₀ hc).mpr (by linarith)) (le_max_right _ _))

/-- A partial lift reaches time T(x,t) ≤ t. For each visited vertex v it
already reaches t on the closed set where the v-coordinate is at least 2c. -/
def PartialLift (p : C(E,B)) (u : C(Space K,E)) (H : C(Space K × I,B))
    (c : ℝ) (S : Finset (Fin n)) : Prop :=
  ∃ (T : C(Space K × I,I)) (g : C(Space K × I,E)),
    (∀ z, T z ≤ z.2) ∧ (∀ z v, v ∈ S → 2*c ≤ (z.1.val v : ℝ) → T z = z.2) ∧
    (∀ x, g (x,0) = u x) ∧ ∀ z, p (g z) = H (z.1,T z)

theorem extend (hp : CubeLifting p) {u : C(Space K,E)} {H : C(Space K × I,B)}
    {c : ℝ} (hc : 0 < c) {S : Finset (Fin n)} (prev : PartialLift p u H c S)
    (v : Fin n) (hv : ∃ s ∈ K, v ∈ s) : PartialLift p u H c (insert v S) := by
  obtain ⟨T,g,tle,done,ini,pr⟩ := prev
  obtain ⟨r,hr⟩ := chart v hv hc
  let R := r.prodMap (ContinuousMap.id I)
  let J : C(Space K × I,Box n × I) :=
    ⟨fun z => (z.1.val,z.2),(continuous_subtype_val.comp continuous_fst).prodMk continuous_snd⟩
  have fixR (z : Space K × I) (h : c ≤ (z.1.val v : ℝ)) : R (J z) = z :=
    Prod.ext (hr z.1 h) rfl
  let a : C(Space K × I,ℝ) := ⟨fun z => (z.1.val v : ℝ),
    continuous_subtype_val.comp ((continuous_apply v).comp (continuous_subtype_val.comp continuous_fst))⟩
  let b : C(Space K × I,I) := ⟨fun z => min z.2 (bump c (a z)),
    continuous_snd.min ((continuous_const.min (continuous_const.max
      ((a.continuous.sub continuous_const).div_const c))).subtype_mk _)⟩
  let U : C(Space K × I,I) := ⟨fun z => max (T z) (b z),T.continuous.max b.continuous⟩
  have ub (z) : U z ≤ z.2 := max_le (tle z) (min_le_left _ _)
  have bz (z) (h : a z ≤ c) : b z = 0 := by
    change min z.2 (bump c (a z)) = 0
    rw [bumpZero hc h,min_eq_right (show (0 : I) ≤ z.2 from z.2.2.1)]
  let D := Box n × I
  let F : C(D × I,B) := H.comp
    ⟨fun w => ((R w.1).1,max (T (R w.1)) w.2),
     (R.continuous.comp continuous_fst).fst.prodMk
       ((T.continuous.comp (R.continuous.comp continuous_fst)).max continuous_snd)⟩
  have start (w) : F (w,0) = p ((g.comp R) w) := by
    change H ((R w).1,max (T (R w)) 0) = p (g (R w))
    rw [max_eq_left (show (0 : I) ≤ T (R w) from (T (R w)).2.1),pr]
  obtain ⟨G,G0,GP⟩ := prism hp n (g.comp R) F start
  let L := G.comp (J.prodMk b)
  have glue (z) (h : c ≤ a z) (e : b z = 0) : L z = g z := by
    change G (J z,b z) = g z
    rw [e,G0]
    exact congrArg g (fixR z h)
  let out : C(Space K × I,E) := ⟨fun z => if c ≤ a z then L z else g z,
    Continuous.if_le L.continuous g.continuous continuous_const a.continuous
      (fun z e => glue z e.le (bz z e.ge))⟩
  refine ⟨U,out,ub,?_,?_,?_⟩
  · intro z i hi h
    apply le_antisymm (ub z)
    rcases Finset.mem_insert.mp hi with rfl|old
    · apply le_trans _ (le_max_right _ (b z))
      change z.2 ≤ min z.2 (bump c (z.1.val i : ℝ))
      rw [bumpOne hc h]
      exact le_min le_rfl z.2.2.2
    · exact (done z i old h).ge.trans (le_max_left _ _)
  · intro x
    change (if c ≤ a (x,0) then L (x,0) else g (x,0)) = u x
    split
    next h => exact (glue _ h (min_eq_left (bump c (a (x,0))).2.1)).trans (ini x)
    next => exact ini x
  · intro z
    change p (if c ≤ a z then L z else g z) = H (z.1,max (T z) (b z))
    split
    next h =>
      apply (GP (J z,b z)).trans
      change H ((R (J z)).1,max (T (R (J z))) (b z)) = _
      rw [fixR z h]
    next h =>
      rw [bz z (le_of_not_ge h),max_eq_left (show (0 : I) ≤ T z from (T z).2.1),pr]

theorem finiteComplex (hp : CubeLifting p) (K : Finset (Finset (Fin n))) : HLP p (Space K) := by
  intro u H h
  let c : ℝ := 1 / (2*((n:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  have vertex (x : Space K) : ∃ i, 2*c ≤ (x.val i : ℝ) := by
    apply Classical.byContradiction
    intro hn
    have hsum : (∑ i, (x.val i : ℝ)) ≤ ∑ _i : Fin n, 2*c :=
      Finset.sum_le_sum fun i _ => le_of_not_ge (fun e => hn ⟨i,e⟩)
    rw [x.property.1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    have lt : (n:ℝ)*(2*c) < 1 := by
      unfold c
      rw [← mul_assoc,← mul_div_assoc,mul_one]
      apply (div_lt_iff₀ (by positivity : (0:ℝ) < 2*((n:ℝ)+1))).mpr
      linarith
    exact (not_lt.mpr hsum) lt
  have inductionStep (S : Finset (Fin n)) : PartialLift p u H c S := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨ContinuousMap.const _ 0,u.comp ContinuousMap.fst,fun z => z.2.2.1,
        fun _ _ hi => False.elim (Finset.not_mem_empty _ hi),fun _ => rfl,fun z => (h z.1).symm⟩
    | @insert v S _ ih =>
      by_cases hv : ∃ s ∈ K, v ∈ s
      · exact extend hp hc ih v hv
      obtain ⟨T,g,tle,done,ini,pr⟩ := ih
      refine ⟨T,g,tle,?_,ini,pr⟩
      intro z i hi bound
      rcases Finset.mem_insert.mp hi with e|old
      · subst i
        obtain ⟨s,hs,hsupp⟩ := z.1.property.2
        have out : v ∉ s := fun vs => hv ⟨s,hs,vs⟩
        rw [hsupp v out] at bound
        linarith
      · exact done z i old bound
  obtain ⟨T,g,_,done,ini,pr⟩ := inductionStep Finset.univ
  refine ⟨g,ini,?_⟩
  rintro ⟨x,t⟩
  obtain ⟨i,hi⟩ := vertex x
  exact (pr (x,t)).trans (congrArg (fun s => H (x,s)) (done (x,t) i (Finset.mem_univ _) hi))

def FinitePolyhedron (D : Type) [TopologicalSpace D] : Prop :=
  ∃ (n : ℕ) (K : Finset (Finset (Fin n))), Nonempty (D ≃ₜ Space K)

def ConditionR (p : C(E,B)) : Prop :=
  Function.Surjective p ∧ ∀ (D : Type) [TopologicalSpace D], FinitePolyhedron D → HLP p D

theorem conditionR (f : Fibration) : ConditionR f.p := by
  refine ⟨onto f,?_⟩
  rintro D _ ⟨n,K,⟨e⟩⟩
  exact retract (finiteComplex f.lift K) ⟨e.symm,e.symm.continuous⟩
    ⟨e,e.continuous⟩ e.symm_apply_apply

end SerreLifting
end Standard
