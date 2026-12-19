import PageRing
namespace R6.PageOperator
open FilteredPage FilteredDGA PageProduct PageRing
noncomputable section
variable {k C : Type} [Field k] [Ring C] [Algebra k C] {S : Data k C}

structure Op (S : Data k C) where
  f : C →ₗ[k] C
  keep : ∀ p x, x ∈ S.F p → f x ∈ S.F p
  next : ∀ p x, S.D x ∈ S.F p → S.D (f x) ∈ S.F p
  prev : ∀ p x, x ∈ S.F p → ∃ y ∈ S.F p, f (S.D x) = S.D y

structure Degrees (S : Data k C) where
  pick : ℤ → C →ₗ[k] C
  idem : ∀ i x, pick i (pick i x) = pick i x
  stable : ∀ p i x, x ∈ S.F p → pick i x ∈ S.F p
  shift : ∀ i x, S.D (pick i x) = pick (i+1) (S.D x)

def parity (M : Model S) : Op S where
  f := M.sign
  keep := M.stable
  next := fun p x h => by rw [M.skew]; exact (S.F p).neg_mem (M.stable p _ h)
  prev := fun p x h => ⟨-M.sign x,(S.F p).neg_mem (M.stable p _ h),by
    rw [map_neg,M.skew,neg_neg]⟩

def degree (G : Degrees S) (i : ℤ) : Op S where
  f := G.pick i
  keep := fun p => G.stable p i
  next := fun p x h => by rw [G.shift]; exact G.stable p _ _ h
  prev := fun p x h => ⟨G.pick (i-1) x,G.stable p _ _ h,by rw [G.shift,sub_add_cancel]⟩

variable (T : Op S) (r p : ℤ)

def actZ : Z S r p →ₗ[k] Z S r p :=
  (T.f.comp (Z S r p).subtype).codRestrict _ fun x =>
    ⟨T.keep _ _ x.property.1,T.next _ _ x.property.2⟩

def act : E S r p →ₗ[k] E S r p :=
  (rel S r p).mapQ _ (actZ T r p) (by
    intro x hx
    have ht : cl S r p x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    obtain ⟨u,hu,h⟩ := (FilteredPage.trivial _ _ _ _).mp ht
    obtain ⟨v,hv,he⟩ := T.prev _ _ hu
    change actZ T r p x ∈ rel S r p
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply (FilteredPage.trivial S r p (actZ T r p x)).mpr
    refine ⟨v,hv,?_⟩
    change T.f x.val - S.D v ∈ _
    rw [← he,← map_sub]
    exact T.keep _ _ h)

def op (L : ℤ → Op S) (r : ℤ) : Total S r →ₗ[k] Total S r :=
  DirectSum.toModule k ℤ _ fun i => (inc S r i).comp (act (L i) r i)

theorem applyOp (L : ℤ → Op S) (x : Z S r p) :
    op L r (atom S r p x) = atom S r p (actZ (L p) r p x) := by
  unfold op atom inc
  rw [LinearMap.comp_apply,DirectSum.toModule_lof]
  rfl

def sign (M : Model S) := op (fun _ => parity M) r
def vert (G : Degrees S) (r b : ℤ) := op (fun i => degree G (i+b)) r

theorem idem (G : Degrees S) (b : ℤ) (x : Total S r) :
    vert G r b (vert G r b x) = vert G r b x := by
  induction x using atoms with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | pure i u =>
    unfold vert
    rw [applyOp,applyOp]
    exact congrArg _ (Subtype.ext (G.idem (i+b) u.val))

def diff (S : Data k C) (r : ℤ) : Total S r →ₗ[k] Total S r :=
  DirectSum.toModule k ℤ _ fun i => (inc S r (i+r)).comp (d S rfl)

theorem onAtom (x : Z S r p) :
    diff S r (atom S r p x) = atom S r (p+r) (onZ S rfl x) := by
  unfold diff atom inc
  rw [LinearMap.comp_apply,DirectSum.toModule_lof]
  rfl

theorem square (S : Data k C) (r : ℤ) (x : Total S r) :
    diff S r (diff S r x) = 0 := by
  induction x using atoms with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | pure i u =>
    rw [onAtom,onAtom,show onZ S (show i+r+r = i+r+r from rfl) (onZ S rfl u) = 0 from
      Subtype.ext (S.sq u.val),map_zero]

theorem shift (G : Degrees S) (b t : ℤ) (ht : t = b+1-r) (x : Total S r) :
    diff S r (vert G r b x) = vert G r t (diff S r x) := by
  induction x using atoms with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | pure i u =>
    unfold vert
    rw [applyOp,onAtom,onAtom,applyOp]
    apply congrArg
    apply Subtype.ext
    change S.D (G.pick (i+b) u.val) = G.pick (i+r+t) (S.D u.val)
    rw [G.shift,show i+b+1 = i+r+t by omega]
end
end R6.PageOperator
