import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# Simultaneous specialization of polynomial vector families

The ambient vector space may be infinite-dimensional. For any finite
family independent at the origin, a polynomial minor witnesses that
the family remains independent at some nonzero scalar.
-/

noncomputable section
namespace CharTwo.Vertex.Transfer

open Polynomial Matrix
set_option autoImplicit false

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Polynomial dependence on one scalar, with vector coefficients. -/
inductive Curve (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    (K → V) → Prop
  | const (x : V) : Curve K V (fun _ => x)
  | add {f g : K → V} (hf : Curve K V f) (hg : Curve K V g) :
      Curve K V (fun t => f t + g t)
  | shift (n : ℕ) {f : K → V} (hf : Curve K V f) :
      Curve K V (fun t => t ^ n • f t)

namespace Curve

theorem sum {f : I → K → V} (S : Finset I) (hf : ∀ i ∈ S, Curve K V (f i)) :
    Curve K V (fun t => ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem linear {f : K → V} (hf : Curve K V f) (ℓ : V →ₗ[K] K) :
    ∃ p : K[X], ∀ t, eval t p = ℓ (f t) := by
  induction hf with
  | const x => exact ⟨C (ℓ x),fun _ => eval_C⟩
  | add _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨p+q,fun t => by rw [eval_add,hp,hq,map_add]⟩
  | shift n _ ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨X^n * p,fun t => by rw [eval_mul,eval_pow,eval_X,hp,map_smul,smul_eq_mul]⟩

/-- Recover all coordinates on an independent family. -/
theorem dual [DecidableEq I] {v : I → V} (h : LinearIndependent K v) :
    ∃ ℓ : I → V →ₗ[K] K, ∀ i j, ℓ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨g,hg⟩ := h.repr.exists_extend
  refine ⟨fun i => Finsupp.lapply i ∘ₗ g,?_⟩
  intro i j
  let x : Submodule.span K (Set.range v) :=
    ⟨v j,Submodule.subset_span (Set.mem_range_self j)⟩
  have he : g (v j) = Finsupp.single j 1 :=
    (LinearMap.congr_fun hg x).trans (h.repr_eq_single j x rfl)
  change g (v j) i = _
  rw [he,Finsupp.single_apply]
  simp only [eq_comm]

theorem nonzero_specialization [Infinite K] {p : K[X]} (hp : eval 0 p ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ eval t p ≠ 0 := by
  by_contra! h
  have he : X * p = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_X,eval_zero]
    by_cases ht : t = 0
    · rw [ht,zero_mul]
    rw [h t ht,mul_zero]
  exact hp (by rw [(mul_eq_zero.mp he).resolve_left X_ne_zero,eval_zero])

/-- A single specialization works for all vectors at once. -/
theorem independent [Fintype I] [Infinite K] {f : K → I → V}
    (hf : ∀ i, Curve K V (fun t => f t i)) (h0 : LinearIndependent K (f 0)) :
    ∃ t : K, t ≠ 0 ∧ LinearIndependent K (f t) := by
  classical
  obtain ⟨ℓ,hℓ⟩ := dual h0
  choose p hp using fun i j => (hf j).linear (ℓ i)
  let A : Matrix I I K[X] := Matrix.of p
  let M (t : K) := (evalRingHom t).mapMatrix A
  have hM (t : K) (i j : I) : M t i j = ℓ i (f t j) := hp i j t
  have hdet (t : K) : eval t A.det = (M t).det := (evalRingHom t).map_det A
  have hM0 : M 0 = 1 := by
    ext i j
    rw [hM,hℓ,Matrix.one_apply]
  obtain ⟨t,ht,hd⟩ := nonzero_specialization (p := A.det) (by
    rw [hdet,hM0,det_one];exact one_ne_zero)
  rw [hdet] at hd
  refine ⟨t,ht,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  have hz : M t *ᵥ c = 0 := by
    funext j
    have hj := congrArg (ℓ j) hc
    rw [map_sum,map_zero] at hj
    rw [Matrix.mulVec,dotProduct,Pi.zero_apply,← hj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM,map_smul,smul_eq_mul,mul_comm]
  have he := congrArg (fun b => (M t)⁻¹ *ᵥ b) hz
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec,mulVec_zero] at he
  exact congrFun he i

end Curve
end CharTwo.Vertex.Transfer
