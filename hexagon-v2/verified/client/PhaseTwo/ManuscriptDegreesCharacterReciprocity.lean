import PhaseTwo.ManuscriptDegreesDuality
import PhaseTwo.ManuscriptDegreesReciprocity

/-! # Rational reciprocity of the full torus character series -/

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

open Polynomial Residue

theorem invert_series :
    MvPowerSeries.map (invert F.P) (Formal.sum (d.cupChar red) id Formal.locallyFinite_id) =
      Formal.sum (d.cupChar red) id Formal.locallyFinite_id := by
  apply Formal.ext
  intro q
  rw [MvPowerSeries.coeff_map,Formal.coefficient_id]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [invert_coeff]
  exact (Opposition.self_dual red d q a).symm

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem invert_twice (s : Polynomial (GroupRing F)) :
    (s.map (invert F.P)).map (invert F.P) = s := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_map,coeff_map]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [invert_coeff,invert_coeff,neg_neg]

theorem symmetric_fraction :
    ∃ p s : Polynomial (GroupRing F), constantCoeff s = 1 ∧
      expand s * Formal.sum (d.cupChar red) id Formal.locallyFinite_id = expand p ∧
      p.map (invert F.P) = p ∧ s.map (invert F.P) = s := by
  obtain ⟨p,s,hs,h⟩ := rational red d
  have hi := congrArg (MvPowerSeries.map (σ := Unit) (invert F.P)) h
  rw [map_mul,expand_map,expand_map,invert_series] at hi
  refine ⟨p*s.map (invert F.P),s*s.map (invert F.P),?_,?_,?_,?_⟩
  · rw [map_mul,hs,one_mul]
    change (s.map _).coeff 0 = 1
    rw [coeff_map,show s.coeff 0 = 1 from hs,map_one]
  · rw [map_mul,map_mul expand,←h]
    ring
  · rw [Polynomial.map_mul,invert_twice]
    apply expand_injective
    rw [map_mul,map_mul expand,←hi,←h]
    ring
  rw [Polynomial.map_mul,invert_twice,mul_comm]

/-- The identity on the three equal series, with the rational identity expressed by
cross multiplication after clearing the same power of the variable on both sides.
Here `reflect b p` is exactly `t^b p(1/t)` for the certified degree bound `b`. -/
theorem character_reciprocity :
    ∃ (p s : Polynomial (GroupRing F)) (b : ℕ), constantCoeff s = 1 ∧
      p.natDegree ≤ b ∧ s.natDegree ≤ b ∧
      expand s * Formal.sum (d.cupChar red) id Formal.locallyFinite_id = expand p ∧
      expand s * Formal.sum (d.extChar red) id Formal.locallyFinite_id = expand p ∧
      expand s * Formal.sum (d.nablaChar red) d.charDegree (d.charDegree_finite red) = expand p ∧
      reflect b p * s = X^d.D * p * reflect b s := by
  obtain ⟨p,s,hc,h,hp,hs⟩ := symmetric_fraction red d
  let b := max p.natDegree s.natDegree
  have h₁ : p.natDegree ≤ b := le_max_left _ _
  have h₂ : s.natDegree ≤ b := le_max_right _ _
  refine ⟨p,s,b,hc,h₁,h₂,h,?_,?_,?_⟩
  · rw [←funext (d.cupChar_eq red)]
    exact h
  · rw [←d.cup_character_series red]
    exact h
  have hr := combined red d h₁ h₂ h
  rwa [hp,hs] at hr


end Rational

end
end PhaseTwo.ManuscriptDegrees
