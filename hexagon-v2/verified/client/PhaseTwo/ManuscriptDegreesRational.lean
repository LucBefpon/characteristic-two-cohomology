import PhaseTwo.ManuscriptDegreesCharacters

/-! # Rationality of the complete torus character series -/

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

/-- An equality of formal series with a quotient of two polynomials,
normalized so that the denominator is invertible at the origin. -/
def HasFraction {R : Type} [CommRing R] (f : Formal.Series R) : Prop :=
  ∃ p s : Polynomial R, Polynomial.constantCoeff s = 1 ∧ expand s * f = expand p

section Fraction
variable {R : Type} [CommRing R] {f g : Formal.Series R}

theorem HasFraction.constant (a : R) : HasFraction (MvPowerSeries.C a) := by
  refine ⟨Polynomial.C a,1,map_one _,?_⟩
  rw [map_one,one_mul,expand_C]

theorem HasFraction.combine (m : Polynomial R) (hf : HasFraction f) (hg : HasFraction g) :
    HasFraction (f + expand m * g) := by
  obtain ⟨p,s,hs,hf⟩ := hf
  obtain ⟨q,t,ht,hg⟩ := hg
  refine ⟨t*p + s*m*q,s*t,by rw [map_mul,hs,ht,one_mul],?_⟩
  rw [map_mul,map_add,map_mul,map_mul,map_mul,← hf,← hg]
  ring

theorem HasFraction.solve (m : Polynomial R) (h0 : Polynomial.constantCoeff m = 0)
    (h : f = g + expand m * f) (hg : HasFraction g) : HasFraction f := by
  obtain ⟨q,t,ht,hg⟩ := hg
  refine ⟨q,t*(1-m),by rw [map_mul,ht,map_sub,map_one,h0,sub_zero,one_mul],?_⟩
  rw [map_mul,map_sub,map_one,mul_assoc,sub_mul,one_mul,← hg]
  exact congrArg ((expand t) * ·) ((sub_eq_iff_eq_add).mpr h)

end Fraction

theorem rational :
    HasFraction (Formal.sum (d.cupChar red) id Formal.locallyFinite_id) := by
  rw [← base red d]
  let := G.H_finiteType
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K G.H
  let : WellFoundedGT (Ideal B) := IsNoetherian.wf (inferInstance : IsNoetherian B B)
  let S : Set (Ideal B) := {I | Stable red d I ∧ ¬HasFraction (series red d I)}
  by_contra hn
  have hbot : Stable red d ⊥ := by
    intro x hx q a
    rw [Ideal.mem_bot] at hx
    rw [hx,map_zero,Ideal.mem_bot]
  obtain ⟨I,⟨hI,hbad⟩,hmax⟩ := wellFounded_gt.has_min S ⟨⊥,hbot,hn⟩
  have good (J : Ideal B) (hJ : Stable red d J) (hlt : I < J) :
      HasFraction (series red d J) := by
    by_contra h
    exact hmax _ ⟨hJ,h⟩ hlt
  apply hbad
  by_cases h : ∀ i : ℕ, 0 < i → ∀ b, ∀ x ∈ part red d i b, x ∈ I
  · rw [at_zero red d I h]
    exact HasFraction.constant _
  push Not at h
  obtain ⟨i,hi,b,x,hx,hx'⟩ := h
  have hne : x ≠ 0 := fun he => hx' (he.symm ▸ I.zero_mem)
  have ho : I < over I x :=
    lt_of_le_not_ge le_sup_left fun h =>
      hx' (h (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))))
  have hu : I ≤ under I x := fun _ hy => mem_under.mpr (I.mul_mem_left x hy)
  have hq := good _ (Stable.over_ideal red d hI hx) ho
  have hc := cut red d hI hx hne
  rcases hu.eq_or_lt with he|he
  · rw [← he] at hc
    exact HasFraction.solve _ (monomial_constant hi b) hc hq
  rw [hc]
  exact HasFraction.combine _ hq (good _ (Stable.under_ideal red d hI hx) he)

/-- All three expressions for the series in the manuscript have a
common rational representative in the group ring of the given torus. -/
theorem character_rational :
    ∃ p s : Polynomial (GroupRing F), Polynomial.constantCoeff s = 1 ∧
      expand s * Formal.sum (d.cupChar red) id Formal.locallyFinite_id = expand p ∧
      expand s * Formal.sum (d.extChar red) id Formal.locallyFinite_id = expand p ∧
      expand s * Formal.sum (d.nablaChar red) d.charDegree (d.charDegree_finite red) = expand p := by
  obtain ⟨p,s,hs,h⟩ := rational red d
  refine ⟨p,s,hs,h,?_,?_⟩
  · rw [← funext (d.cupChar_eq red)]
    exact h
  rw [← d.cup_character_series red]
  exact h


end Rational

end
end PhaseTwo.ManuscriptDegrees
