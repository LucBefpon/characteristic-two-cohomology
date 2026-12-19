import CharTwo.SmoothNormal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Relative Frobenius and geometric reducedness

On a smooth finite type coordinate algebra A the squares of every
linearly independent family remain linearly independent over the given
field. The assertion goes beyond reducedness over an imperfect field.
It gives a linear lift of the square of each scalar functional, used to
prove that A tensored with any reduced algebra is reduced.
-/
namespace CharTwo
noncomputable section
open MvPolynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K A P : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P] [Algebra K P]

namespace Cartier
variable (C : Cartier A)

theorem part_ext {x : A} (h : ∀ i, C.part i x = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := C.recover x
  rw [← hs s le_rfl]
  exact Finset.sum_eq_zero (fun i _ => by rw [h, sq, zero_mul, zero_mul])

theorem extract_scalar (b : Cartier K) (ι : Type) (i : b.Index) (c : K) :
    b.extract ((0 : ι →₀ ℕ), i) (algebraMap K (MvPolynomial ι K) c) =
      algebraMap K _ (b.part i c) := by
  classical
  rw [← C_eq_algebraMap, ← monomial_zero', extract_monomial]
  have h : parity (0 : ι →₀ ℕ) = 0 := by ext; rfl
  have h' : half (0 : ι →₀ ℕ) = 0 := by ext; simp [half]
  rw [ite_eq_left h, h']

end Cartier

namespace SquareLift
variable {ι : Type} {p : MvPolynomial ι K →ₐ[K] A} (s : SquareLift p) [CharP K 2]
  (b : Cartier K)

theorem descend_scalar (i : b.Index) (c : K) :
    s.descend (b.polynomial ι) (0, i) (algebraMap K A c) = algebraMap K A (b.part i c) := by
  have eq : Ideal.Quotient.mk _ (s.rep (algebraMap K A c)) =
      Ideal.Quotient.mk (squareIdeal (RingHom.ker p)) (algebraMap K (MvPolynomial ι K) c) := by
    rw [s.represents, s.lift.commutes]
    rfl
  change p ((b.polynomial ι).part (0, i) _) = _
  refine (part_congr (b.polynomial ι) (0, i) eq).trans ?_
  exact (congrArg p (b.extract_scalar ι i c)).trans (p.commutes _)

include s in
theorem linearIndependent_squares {τ : Type} {x : τ → A} (hx : LinearIndependent K x) :
    LinearIndependent K (fun i => (x i)^2) := by
  rw [linearIndependent_iff'] at hx ⊢
  intro u g h i hi
  apply (Cartier.field K).part_ext
  intro j
  let d := s.descend ((Cartier.field K).polynomial ι) (0, j)
  apply hx u (fun i => (Cartier.field K).part j (g i)) _ i hi
  have he : ∀ i, d (g i • (x i)^2) = (Cartier.field K).part j (g i) • x i := by
    intro k
    rw [Algebra.smul_def, mul_comm, Algebra.smul_def, mul_comm _ (x k)]
    exact (s.descend_project _ _ _ _).trans (congrArg (x k * ·) (s.descend_scalar _ _ _))
  have hl := congrArg d h
  simp only [map_sum, he, map_zero] at hl
  exact hl

end SquareLift

namespace AffineGroup
variable {G : AffineGroup K A} [CharP K 2] [Algebra.FiniteType K A]

theorem Smooth.linearIndependent_squares (s : G.Smooth)
    {ι : Type} {x : ι → A} (hx : LinearIndependent K x) :
    LinearIndependent K (fun i => (x i)^2) := by
  obtain ⟨_, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType K A)
  obtain ⟨r⟩ := s.squareLift p hp
  exact r.linearIndependent_squares hx

/-- For every linear functional u the square of u factors linearly
through the relative Frobenius. -/
theorem Smooth.dual_square (s : G.Smooth) (u : A →ₗ[K] K) :
    ∃ v : A →ₗ[K] K, ∀ a, v (a ^ 2) = u a ^ 2 := by
  let b := Module.Basis.ofVectorSpace K A
  let h := s.linearIndependent_squares b.linearIndependent
  let l := (Finsupp.linearCombination K fun i => (u (b i)) ^ 2).comp h.repr
  obtain ⟨v, hv⟩ := l.exists_extend
  have bv (i) : v (b i ^ 2) = u (b i) ^ 2 := by
    let t : Submodule.span K (Set.range fun i => b i ^ 2) :=
      ⟨b i ^ 2, Submodule.subset_span ⟨i, rfl⟩⟩
    have ht := LinearMap.congr_fun hv t
    change v (b i ^ 2) = Finsupp.linearCombination K _ (h.repr t) at ht
    rwa [h.repr_eq_single i t rfl, Finsupp.linearCombination_single, one_smul] at ht
  refine ⟨v, fun a => ?_⟩
  have ha : a ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact bv i
  | zero => simp
  | add a c _ _ ha hc => rw [add_sq K, map_add, ha, hc, map_add, add_sq K]
  | smul k a _ ha => rw [smul_pow, map_smul, ha, map_smul, smul_pow]

end AffineGroup
end
end CharTwo
