import PhaseTwo.ManuscriptEarlySpecialByIsogeny

/-! # A trace test in the scalar quotient -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open scoped TensorProduct
namespace ByScalars
variable (K) (h : p ∣ n+1) [Algebra K R]

variable {K}
omit [NeZero n] [IsAlgClosed K] in
theorem trace_conj {i j : I n} (hij : i ≠ j) (x : Mat n K) (c : K) :
    Special.tr (x * (transvec hij c * x * (transvec hij c)⁻¹)) =
      Special.tr (x ^ 2) + (c * x j i) ^ 2 := by
  rw [transvec_inv_charTwo,Special.tr,Special.tr,pow_two x]
  let E : MatrixN n K := Matrix.single i j c
  have he : (x * (transvec hij c * x * transvec hij c)).val =
      x.val * x.val + (x.val * E * x.val + x.val * x.val * E) + x.val * (E * x.val * E) := by
    have ht : (transvec hij c).val = 1 + E := rfl
    simp only [Matrix.SpecialLinearGroup.coe_mul,ht,add_mul,mul_add,one_mul,mul_one,
      Matrix.mul_assoc]
    abel
  rw [he,Matrix.trace_add,Matrix.trace_add,Matrix.trace_add,
    Matrix.trace_mul_comm (x.val * E) x.val,← Matrix.mul_assoc,CharTwo.add_self_eq_zero,add_zero,
    Matrix.trace_mul_comm x.val (E * x.val * E)]
  dsimp only [E]
  rw [Matrix.single_mul_mul_single,Matrix.trace_single_mul,smul_eq_mul,mul_assoc (c * x j i),
    pow_two (c * x j i)]
  rfl

omit [NeZero n] [IsAlgClosed K] in
theorem trace_zero (x : Mat n K) (r : ℕ) :
    Special.tr (x^(2^r : ℕ)) = 0 ↔ Special.tr x = 0 := by
  induction r with
  | zero => rw [pow_zero,pow_one]
  | succ r ih =>
    rw [pow_succ,pow_mul,pow_two _]
    change ((x ^ (2^r : ℕ)).val * _).trace = 0 ↔ _
    rw [ManuscriptLate.Special.trace_square K,mul_eq_zero,or_self]
    exact ih

theorem trace_vanish {g : (group K n).Point K}
    (hg : ∃ r : ℕ, (projection K h).point g ^ (2^r : ℕ) = 1) :
    Special.tr (points K n K g) = 0 ↔ Special.tr (1 : Mat n K) = 0 := by
  obtain ⟨r,hr⟩ := hg
  rw [← trace_zero _ r,← map_pow]
  obtain ⟨u,hu,he⟩ := (kernel K h _).mp ((map_pow _ g _).trans hr)
  have ht : Special.tr (points K n K (scale K n u)) = (u : K) * Special.tr (1 : Mat n K) := by
    change ∑ i : I n, points K n K (scale K n u) i i = ↑u * ∑ i : I n, (1 : Mat n K) i i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [scale_entry K u (powered h hu),ite_eq_left rfl]
    simp
  rw [he,ht,mul_eq_zero,or_iff_right u.ne_zero]

end ByScalars

end
end PhaseTwo.Manuscript.Special
