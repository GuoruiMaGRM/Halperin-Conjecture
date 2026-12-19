import BranchLength
namespace R6.C7
open PowerTransfer
variable {B T E : Type} [CommRing B] [CommRing T] [CommRing E] {h : B}
def Kill (L : Type) [CommRing L] (q : ℕ) := ∀ x : L, IsNilpotent x → x^q = 0
def Clear (A : Model B T E h) (M : ℕ) :=
  ∀ x ∈ A.N, ∃ y ∈ A.R, A.red (A.incl h)^M * x = A.red y
def Deep (A : Model B T E h) (c : E) (d : ℕ) :=
  c ∈ A.N ∧ ∃ z ∈ A.N, c^d = A.red (A.incl h)*z

variable (A : Model B T E h) (p : ℕ) [Fact p.Prime] [CharP T p]
theorem equal {r : ℕ} (kill : Kill T (p^r)) (x y : T) (e : A.red x = A.red y) :
    iterateFrobenius T p r x = iterateFrobenius T p r y := by
  rw [← sub_eq_zero,← map_sub,iterateFrobenius_def]
  exact kill _ (A.nil (x-y) (by rw [map_sub,e,sub_self]))

omit [CharP T p] in
theorem later {r : ℕ} (kill : Kill T (p^r)) (m : ℕ) : Kill T (p^(m+r)) := by
  intro x hx
  rw [add_comm,pow_add,pow_mul,kill x hx,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem special (D : Stage.Rings B T E h) {q : ℕ}
    (kill : Kill (B ⧸ Ideal.span {h}) q)
    (z : T) (hz : z ∈ D.R) (n : ℕ) (w : T) (hw : w ∈ D.R)
    (eq : z^n = Stage.incl D h * w) :
    ∃ v ∈ D.R, z^q = Stage.incl D h * v := by
  obtain ⟨⟨x,s⟩,es⟩ := IsLocalization.surj D.U (⟨z,hz⟩ : D.R)
  have ex : z * Stage.incl D s.val = Stage.incl D x := congrArg Subtype.val es
  have div : ∃ b, x^n = h*b := by
    apply contract (Stage.model D) _ (w * Stage.incl D s.val ^ n)
      (D.R.mul_mem hw (D.R.pow_mem (Stage.model D |>.contains _) _))
    change Stage.incl D (x^n) = Stage.incl D h * _
    rw [map_pow,← ex,mul_pow,eq,mul_assoc]
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (kill (Ideal.Quotient.mk _ x) ⟨n, by
      rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]; exact div⟩))
  obtain ⟨u,hu⟩ := (IsLocalization.map_units D.R s).exists_right_inv
  have inv : Stage.incl D s.val * u.val = 1 := congrArg Subtype.val hu
  refine ⟨Stage.incl D b * u.val^q,D.R.mul_mem ((Stage.model D).contains _) (D.R.pow_mem u.property _),?_⟩
  rw [← mul_assoc,← map_mul,← hb,map_pow,← ex,← mul_pow,mul_assoc,inv,mul_one]

theorem liftPower {m r d M : ℕ} (cl : Clear A M) (le : d*M ≤ p^m)
    (kill : Kill T (p^r))
    (sp : ∀ z ∈ A.R, ∀ n : ℕ, ∀ w ∈ A.R, z^n = A.incl h * w →
      ∃ v ∈ A.R, z^(p^r) = A.incl h * v)
    (x : T) (deep : Deep A (A.red x) d) :
    ∃ z ∈ A.R, iterateFrobenius T p (m+r) x = A.incl h * z := by
  obtain ⟨mem,u,hu,eq⟩ := deep
  obtain ⟨z,hz,ez⟩ := cl (u^M * A.red x^(p^m-d*M))
    (A.N.mul_mem (A.N.pow_mem hu _) (A.N.pow_mem mem _))
  have lift : A.red (x^(p^m)) = A.red z := by
    rw [map_pow,← ez,← mul_assoc,← mul_pow,← eq,← pow_mul,← pow_add,Nat.add_sub_of_le le]
  obtain ⟨w,hw,ew⟩ := cl (u^(M+1)) (A.N.pow_mem hu _)
  have e : A.red (z^(d*(M+1))) = A.red (A.incl h * w^(p^m) * A.incl h^(p^m-1)) := by
    have hp : 1 ≤ p^m := pow_pos (Fact.out : p.Prime).pos _
    rw [map_pow,← lift,map_pow,← pow_mul,mul_comm (p^m),pow_mul,pow_mul,eq,mul_pow,
      pow_succ',mul_assoc,ew, map_mul,map_mul,map_pow,map_pow,mul_pow,
      mul_comm (A.red (A.incl h)) (A.red w ^ (p^m)),mul_assoc,← pow_succ',Nat.sub_add_cancel hp,mul_comm]
  obtain ⟨n,hn⟩ := A.nil _ (by rw [map_sub,e,sub_self] :
    A.red (z^(d*(M+1)) - A.incl h*w^(p^m)*A.incl h^(p^m-1)) = 0)
  let t : A.R := ⟨A.incl h,A.contains _⟩
  let y : A.R := ⟨z,hz⟩
  let b : A.R := ⟨w,hw⟩
  let f := Ideal.Quotient.mk (Ideal.span {t})
  have ft : f t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h0 : (y^(d*(M+1)) - t*b^(p^m)*t^(p^m-1))^n = 0 := Subtype.ext hn
  have h1 := congrArg f h0
  simp only [map_pow,map_sub,map_mul,ft,zero_mul,sub_zero,map_zero] at h1
  rw [← pow_mul,← map_pow] at h1
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  obtain ⟨v,hv,ev⟩ := sp z hz _ a.val a.property (congrArg Subtype.val ha)
  refine ⟨v,hv,?_⟩
  rw [iterateFrobenius_def,pow_add,pow_mul,← ev]
  exact equal A p kill _ _ lift
end R6.C7
