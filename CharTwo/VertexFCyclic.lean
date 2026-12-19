import CharTwo.VertexFDualCoordinates
import CharTwo.VertexFOperator

/-!
# The relative dual made cyclic by a single Cartier operator

Let S ⊂ R be a finite free extension of domains. Write T and f for
Cartier operators on S and R. Suppose every S-linear functional m
admits p with T(p(x)) = m(f(x)). Suppose also that iterates of f
with multipliers split every nonzero element of R.

Generic cyclicity gives a nonzero a and b with p(bx) = m(ax).
The denominators u admitting n(ax) = m(bux) are closed under f, by
applying T to n(x²). As a is one such denominator, so is 1. The
resulting n intertwines f and T. A second application of the same
splitting property promotes generic cyclicity of n to cyclicity on R.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

set_option autoImplicit false
variable {R S B : Type} [CommRing S] [CommRing R] [Algebra S R] [Fintype B]
    {f : R →+ R} {T : S →+ S} {m p : R →ₗ[S] S} {a b : R}

/-- The lifting property on functionals furnished by the polynomial trace. -/
def Lifts (T : S →+ S) (f : R →+ R) : Prop :=
  ∀ m : R →ₗ[S] S, ∃ p : R →ₗ[S] S, ∀ x, T (p x) = m (f x)

theorem FLinear.square (hf : FLinear 1 f) (x y : R) : f (x^2*y) = x*f y := hf _ _

def times (m : R →ₗ[S] S) (a : R) : R →ₗ[S] S :=
  m.comp (LinearMap.mulLeft S a)

theorem times_apply (m : R →ₗ[S] S) (a x : R) : times m a x = m (a*x) := rfl

variable [CharP R 2]

def transform (hT : FLinear 1 T) (m : R →ₗ[S] S) : R →ₗ[S] S where
  toFun x := T (m (x^2))
  map_add' x y := by
    have he : (x+y)^2 = x^2+y^2 := map_add (frobenius R 2) _ _
    rw [he,map_add,map_add]
  map_smul' s x := by
    change T (m ((s • x)^2)) = s * T (m (x^2))
    rw [Algebra.smul_def,mul_pow,← map_pow,← Algebra.smul_def,map_smul,smul_eq_mul,hT.square]

theorem remove (hf : FLinear 1 f) (hT : FLinear 1 T)
    (hp : ∀ x, T (p x) = m (f x)) (he : ∀ x, p (b*x) = m (a*x))
    (ha : Reaches f a) : ∃ n : R →ₗ[S] S, ∀ x, n (a*x) = m (b*x) := by
  have step (u : R) (h : ∃ n : R →ₗ[S] S, ∀ x, n (a*x) = m (b*u*x)) :
      ∃ n : R →ₗ[S] S, ∀ x, n (a*x) = m (b*f u*x) := by
    obtain ⟨n,hn⟩ := h
    refine ⟨transform hT n,fun x => ?_⟩
    change T (n ((a*x)^2)) = _
    rw [mul_pow,pow_two,mul_assoc,hn]
    rw [show b*u*(a*x^2) = a*(b*(x^2*u)) from ?_]
    · rw [← he,show b*(b*(x^2*u)) = (b*x)^2*u by ring,hp,hf.square]
      congr 1
      ring
    ring
  obtain ⟨k,y,hy⟩ := ha
  have hi : ∀ i, ∃ n : R →ₗ[S] S, ∀ x, n (a*x) = m (b*iterate f i (a*y)*x) := by
    intro i
    induction i with
    | zero =>
      refine ⟨times m (b*y),fun x => ?_⟩
      rw [times_apply,iterate_zero]
      congr 1
      ring
    | succ i ih => rw [iterate_succ];exact step _ ih
  simpa only [hy,mul_one] using hi k


variable [IsDomain S] [IsDomain R] (E : Module.Basis B S R)

omit [CharP R 2] in
include E in
theorem fixed (hf : FLinear 1 f) (hT : FLinear 1 T)
    (hp : ∀ x, T (p x) = m (f x)) (he : ∀ x, p (b*x) = m (a*x))
    (ha : a ≠ 0) {n : R →ₗ[S] S} (hn : ∀ x, n (a*x) = m (b*x))
    (x : R) : T (n x) = n (f x) := by
  have hz (z : R) : T (n (a^2*z)) = n (f (a^2*z)) := by
    rw [hf.square,hn,pow_two,mul_assoc,hn,mul_left_comm b a,← he,← mul_assoc b b,
      ← pow_two,hp,hf.square]
  obtain ⟨s,hs,t,ht⟩ := norm E ha
  have h := hz (t^2*x)
  rw [← mul_assoc,← mul_pow,← ht,hf.square,← map_pow,← Algebra.smul_def,
    map_smul,smul_eq_mul,hT.square,← Algebra.smul_def,map_smul,smul_eq_mul] at h
  exact mul_left_cancel₀ hs h

include E in
theorem fixed_exists (hf : Exhaustive f) (hT : FLinear 1 T) (hl : Lifts T f) :
    ∃ n : R →ₗ[S] S, (∃ x, n x ≠ 0) ∧ ∀ x, T (n x) = n (f x) := by
  have h1 : ∃ i, (E.repr 1) i ≠ 0 := by
    by_contra! hn
    have he := E.sum_repr 1
    simp only [hn,zero_smul,Finset.sum_const_zero] at he
    exact one_ne_zero he.symm
  obtain ⟨i,hi⟩ := h1
  let m := E.coord i
  have hm : ∃ x, m x ≠ 0 := ⟨1,hi⟩
  obtain ⟨p,hp⟩ := hl m
  obtain ⟨b,hb,h⟩ := dual_denominator E hm
  obtain ⟨a,he⟩ := h p
  have ha : a ≠ 0 := by
    intro h0
    obtain ⟨y,hy⟩ := hf.onto
    have hz : p y ≠ 0 := by
      intro h'
      have h'' := hp y
      rw [h',map_zero,hy] at h''
      exact hi h''.symm
    apply hb
    apply detect E ⟨y,hz⟩
    intro x
    rw [he,h0,zero_mul,map_zero]
  obtain ⟨n,hn⟩ := remove hf.linear hT hp he (hf.reaches _ ha)
  refine ⟨n,?_,fixed E hf.linear hT hp he ha hn⟩
  by_contra! hz
  exact hb (detect E hm (fun x => (hn x).symm.trans (hz _)))

/-- Every linear functional is a multiple of the chosen one after
multiplication by this common scalar. -/
def Clears (m : R →ₗ[S] S) (c : R) : Prop :=
  ∀ n : R →ₗ[S] S, ∃ a : R, ∀ x, n (c*x) = m (a*x)

omit [CharP R 2] [IsDomain S] [IsDomain R] in
theorem Clears.mul {c : R} (h : Clears m c) (y : R) : Clears m (c*y) := by
  intro n
  obtain ⟨a,ha⟩ := h n
  refine ⟨a*y,fun x => ?_⟩
  rw [mul_assoc,ha,mul_assoc]

omit [CharP R 2] [IsDomain S] [IsDomain R] in
theorem Clears.step {c : R} (h : Clears m c) (hf : FLinear 1 f) (hl : Lifts T f)
    (hm : ∀ x, T (m x) = m (f x)) : Clears m (f c) := by
  intro n
  obtain ⟨p,hp⟩ := hl n
  obtain ⟨a,ha⟩ := h p
  refine ⟨f a,fun x => ?_⟩
  rw [mul_comm,← hf.square,← hp,mul_comm (x^2),ha,hm,mul_comm a,hf.square,mul_comm]

omit [CharP R 2] in
include E in
theorem fixed_cyclic (hf : Exhaustive f) (hl : Lifts T f)
    (hn : ∃ x, m x ≠ 0) (hm : ∀ x, T (m x) = m (f x)) :
    ∀ n : R →ₗ[S] S, ∃ a : R, ∀ x, n x = m (a*x) := by
  obtain ⟨c,hc,h⟩ := dual_denominator E hn
  obtain ⟨k,y,hy⟩ := hf.reaches c hc
  have hi : ∀ j, Clears m (iterate f j (c*y)) := by
    intro j
    induction j with
    | zero => exact Clears.mul h _
    | succ j ih => rw [iterate_succ];exact ih.step hf.linear hl hm
  simpa only [Clears,hy,one_mul] using hi k

include E in
theorem cyclic (hf : Exhaustive f) (hT : FLinear 1 T) (hl : Lifts T f) :
    ∃ m : R →ₗ[S] S, (∀ x, T (m x) = m (f x)) ∧
      ∀ n : R →ₗ[S] S, ∃ a : R, ∀ x, n x = m (a*x) := by
  obtain ⟨m,hn,hm⟩ := fixed_exists E hf hT hl
  exact ⟨m,hm,fixed_cyclic E hf hl hn hm⟩

end CharTwo.Vertex.FRegular
