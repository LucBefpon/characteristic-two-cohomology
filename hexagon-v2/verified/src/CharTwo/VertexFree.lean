import CharTwo.VertexGradedQuotient
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Weighted free polynomial presentations

A finite homogeneous polynomial basis gives an ordinary vector-space
basis indexed by pairs of a generator and a monomial. This indexing keeps
both the module shifts and the cohomological degree of every variable
explicit. It will also let us transfer a presentation across a filtration.
-/

noncomputable section
namespace CharTwo.Vertex

open MvPolynomial
set_option autoImplicit false

variable {σ K R B : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}

namespace Regular.Grading

variable (G : Grading (algebraMap K R) H)

theorem smul (c : K) (q : ℤ) (x : R) : G.proj q (c • x) = c • G.proj q x := by
  rw [Algebra.smul_def,Algebra.smul_def,G.times (G.scalar c),sub_zero]

theorem fixed_iff (q : ℤ) (x : R) : G.proj q x = x ↔ H q x := by
  constructor
  · intro h
    exact h ▸ G.homogeneous q x
  exact G.fixed

/-- Homogeneous vectors of a fixed degree. -/
def part (G : Grading (algebraMap K R) H) (q : ℤ) : Submodule K R where
  carrier := {x | H q x}
  zero_mem' := (G.fixed_iff _ _).mp (map_zero _)
  add_mem' := fun hx hy => (G.fixed_iff _ _).mp (by rw [map_add,G.fixed hx,G.fixed hy])
  smul_mem' := fun a x hx => (G.fixed_iff _ _).mp (by rw [G.smul,G.fixed hx])

theorem mem_part (q : ℤ) (x : R) : x ∈ G.part q ↔ H q x := Iff.rfl

include G in
theorem prod {q : σ → ℤ} {u : σ → R} (T : Finset σ)
    (h : ∀ i, H (q i) (u i)) : H (∑ i ∈ T, q i) (∏ i ∈ T, u i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using G.scalar 1
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact G.multiply (h i) ih

end Regular.Grading

namespace Free

open Regular

abbrev Key (σ B : Type) := B × (σ →₀ ℕ)

/-- Internal degree of a generator times a monomial in the parameters. -/
def weight (d : ℕ) (w : B → ℕ) (k : Key σ B) : ℕ := d * Finsupp.degree k.2 + w k.1

/-- A basis candidate indexed by the generator and exponent vector. -/
def word (r : σ → R) (g : B → R) (k : Key σ B) : R :=
  (k.2.prod fun i n => r i ^ n) * g k.1

theorem word_zero (r : σ → R) (g : B → R) (b : B) : word r g (b,0) = g b := by
  simp [word]

theorem word_succ (r : σ → R) (g : B → R) (b : B) (a : σ →₀ ℕ) (i : σ) :
    word r g (b,Finsupp.single i 1+a) = r i * word r g (b,a) := by
  simp only [word]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i (n : ℕ) => r i ^ n) (pow_zero _),pow_one,mul_assoc]

theorem word_smul (r : σ → R) (g : B → R) (b : B) (a : σ →₀ ℕ) (c : K) :
    aeval r (monomial a c) * g b = c • word r g (b,a) := by
  rw [aeval_monomial,mul_assoc,Algebra.smul_def]
  rfl

theorem word_grade (G : Grading (algebraMap K R) H) (hr : ∀ i, H d (r i))
    (hg : ∀ b, H (w b) (g b)) (k : Key σ B) : H (weight d w k) (word r g k) := by
  let q : σ → ℤ := fun i => (k.2 i : ℤ)*d
  have he : (weight d w k : ℤ) = (∑ i ∈ k.2.support, q i) + w k.1 := by
    rw [weight,Finsupp.degree_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,
      mul_comm,Finset.sum_mul]
  rw [he]
  exact G.multiply (G.prod (u := fun i => r i ^ k.2 i) _
    (fun i => G.power (hr i) _)) (hg _)

variable [Fintype σ]

/-- A finite free polynomial module presentation with a uniform variable
degree and the numerical shift bound for positive-total-degree vanishing. -/
structure Presentation (K : Type) [Field K] [Algebra K R]
    (H : ℤ → R → Prop) (d : ℕ) (w : B → ℕ) (r : σ → R) (g : B → R) : Prop where
  pos : 0 < d
  bound (b) : (w b : ℤ) ≤ ((d : ℤ)-1) * Fintype.card σ
  parameter (i) : H d (r i)
  generator (b) : H (w b) (g b)
  independent : LinearIndependent K (word r g)
  spanning : Submodule.span K (Set.range (word r g)) = ⊤

namespace Presentation

variable (P : Presentation K H d w r g)

def basis (P : Presentation K H d w r g) : Module.Basis (Key σ B) K R :=
  Module.Basis.mk P.independent P.spanning.ge

theorem basis_eq (k : Key σ B) : P.basis k = word r g k :=
  congrFun (Module.Basis.coe_mk P.independent P.spanning.ge) k

include P in
theorem term (G : Grading (algebraMap K R) H) (k : Key σ B) :
    H (weight d w k) (word r g k) := word_grade G P.parameter P.generator k

theorem project_repr (G : Grading (algebraMap K R) H) (q : ℤ) (x : R) (k : Key σ B) :
    P.basis.repr (G.proj q x) k = if q = (weight d w k : ℤ) then P.basis.repr x k else 0 := by
  classical
  have hx : x ∈ Submodule.span K (Set.range (word r g)) := by rw [P.spanning];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [G.on_pure (P.term G j),← P.basis_eq]
    by_cases he : j = k
    · subst j
      split <;> simp
    split <;> split <;> simp [he]
  | zero => simp
  | add _ _ _ _ hx hy =>
    simp only [map_add,Finsupp.add_apply,hx,hy]
    split <;> simp
  | smul c x _ hx =>
    rw [G.smul,map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply,hx]
    split <;> simp

end Presentation
end Free
end CharTwo.Vertex
