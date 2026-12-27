import PhaseTwo.RootFieldNormalize

/-! # Every geometric root parameter for a split torus admits a rational normalization -/
namespace PhaseTwo.RootField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
    [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    (red : G.Reductive) {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    (a : F.P) (ha : a ≠ 0) (c : (G.extendField L).Arc L) (hc : c.tangent ≠ 0)
    (hw : ∀ t x, F.T.τ t * c.specialize x * (F.T.τ t)⁻¹ = c.specialize ((character a t : L) * x))

include red hs ha hc hw

/-- One rational value with nonzero parameter. Works for either sign and
for curves obtained by composing root group maps with a Levi inclusion. -/
theorem rational :
    ∃ (t : Lˣ) (z : G.Point K), c.specialize (t : L) = HeightConjugate.extendPoint L z := by
  obtain ⟨t,φ,_,h⟩ := all_values red hs a ha c hc hw
  refine ⟨t,φ.point (linePoint K (1 : K)),?_⟩
  apply (G.restrictPoint L L).injective
  rw [HeightConjugate.extendPoint_eq]
  have he := h 1
  rw [mul_one] at he
  rw [he]
  change _ = Point.extend (Algebra.ofId K L) (φ.point (linePoint K (1 : K)))
  rw [map_linePoint,map_one]

end
end PhaseTwo.RootField

