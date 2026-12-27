import PhaseTwo.ManuscriptDegreesCharacterReciprocity

/-! # The printed identity in the fraction field of the torus group ring with one variable -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

open Polynomial

section
variable {R : Type} [CommRing R] [IsDomain R]

abbrev inclusion (R : Type) [CommRing R] [IsDomain R] : R[X] →+* FractionRing R[X] :=
  algebraMap R[X] (FractionRing R[X])

/-- Substitution of the reciprocal of the variable, leaving the coefficients alone. -/
def inverseVariable (R : Type) [CommRing R] [IsDomain R] : R[X] →+* FractionRing R[X] :=
  eval₂RingHom ((inclusion R).comp C) ((inclusion R X)⁻¹)

theorem at_variable (p : R[X]) :
    eval₂ ((inclusion R).comp C) (inclusion R X) p = inclusion R p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [eval₂_add,ha,hb,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_X_pow,RingHom.comp_apply,
      map_mul,map_pow]

theorem at_inverse {p : R[X]} {b : ℕ} (hp : p.natDegree ≤ b) :
    inverseVariable R p * (inclusion R X)^b = inclusion R (reflect b p) := by
  have hn : inclusion R X ≠ 0 :=
    (map_ne_zero_iff (inclusion R) (IsFractionRing.injective _ _)).mpr X_ne_zero
  let := invertibleOfNonzero hn
  have h := eval₂_reflect_mul_pow ((inclusion R).comp C) (inclusion R X) b (reflect b p)
    (natDegree_reflect_le.trans (max_le le_rfl hp))
  rw [reflect_reflect,invOf_eq_inv,at_variable] at h
  exact h

theorem quotients {p s : R[X]} {b n : ℕ} (hc : constantCoeff s = 1)
    (hp : p.natDegree ≤ b) (hs : s.natDegree ≤ b)
    (hr : reflect b p * s = X^n * p * reflect b s) :
    inclusion R s ≠ 0 ∧ inverseVariable R s ≠ 0 ∧
    inverseVariable R p / inverseVariable R s =
      inclusion R X ^ n * (inclusion R p / inclusion R s) := by
  have hi : Function.Injective (inclusion R) := IsFractionRing.injective _ _
  have h0 : s ≠ 0 := fun h => by rw [h,map_zero] at hc;exact zero_ne_one hc
  have h₁ := (map_ne_zero_iff _ hi).mpr h0
  have h₂ : inverseVariable R s ≠ 0 := by
    intro h
    have hz := at_inverse hs
    rw [h,zero_mul,eq_comm,map_eq_zero_iff _ hi,reflect_eq_zero_iff] at hz
    exact h0 hz
  refine ⟨h₁,h₂,?_⟩
  rw [←mul_div_assoc,div_eq_div_iff h₂ h₁]
  apply mul_right_cancel₀ (pow_ne_zero b ((map_ne_zero_iff _ hi).mpr X_ne_zero))
  have he := congrArg (inclusion R) hr
  rw [map_mul,map_mul (inclusion R),map_mul (inclusion R),map_pow (inclusion R),
    ←at_inverse hp,←at_inverse hs] at he
  calc
    _ = inverseVariable R p * (inclusion R X)^b * inclusion R s := by ring
    _ = _ := he.trans (by ring)

end

/-- A single normalized rational representative of the Ext, cup and induced-section series
satisfies the asserted identity at the inverse variable in `Frac(ℤ[P][X])`. -/
theorem poincare (red : G.Reductive) (d : F.Data) :
    ∃ p s : Polynomial (GroupRing F), constantCoeff s = 1 ∧
      expand s * Formal.sum (d.cupChar red) id Formal.locallyFinite_id = expand p ∧
      expand s * Formal.sum (d.extChar red) id Formal.locallyFinite_id = expand p ∧
      expand s * Formal.sum (d.nablaChar red) d.charDegree (d.charDegree_finite red) = expand p ∧
      inclusion (GroupRing F) s ≠ 0 ∧ inverseVariable (GroupRing F) s ≠ 0 ∧
      inverseVariable (GroupRing F) p / inverseVariable (GroupRing F) s =
        inclusion (GroupRing F) X ^ d.D * (inclusion (GroupRing F) p / inclusion (GroupRing F) s) := by
  obtain ⟨p,s,b,hc,hp,hs,hu,he,hn,hr⟩ := character_reciprocity red d
  exact ⟨p,s,hc,hu,he,hn,quotients hc hp hs hr⟩


end Rational

end
end PhaseTwo.ManuscriptDegrees
