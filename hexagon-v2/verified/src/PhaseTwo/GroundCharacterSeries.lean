import PhaseTwo.GroundCharacterExt
import PhaseTwo.GroundCharacterNabla

/-!
# The formal character series over the split field

All four series use the integral group ring of the specified split torus.
Their coefficients are computed over K using scheme weights. Only the
combinatorial data of the positive system refer to the geometric field.
-/
namespace PhaseTwo.GroundCharacter
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open UpperField HeightField HeightKernel FrobeniusAction GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
variable [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

def sectionSeries (σ : (splitTorus K F.rank).Hom G.frobeniusTwist) :
    Formal.Series (AddMonoidAlgebra ℤ F.P) :=
  Formal.sum (sectionChar (σ := σ) red d) d.charDegree (d.charDegree_finite (red.extendField L))

structure Identity (red : G.Reductive) (d : F.Data)
    (σ : (splitTorus K F.rank).Hom G.frobeniusTwist) : Prop where
  ext : Formal.sum (extChar red σ) id Formal.locallyFinite_id = sectionSeries red d σ
  bar : Formal.sum (barChar red σ) id Formal.locallyFinite_id = sectionSeries red d σ
  tate : Formal.sum (tateChar red σ) id Formal.locallyFinite_id = sectionSeries red d σ
  exponent : ∀ i : d.Λ, (d.charDegree i : ℤ) = pair i.val (∑ b ∈ d.cascade, d.coroot b)
  finite : Formal.LocallyFinite d.charDegree
  piece : ∀ (q : ℕ) (I : Finset d.Λ), (∀ i, i ∈ I ↔ d.charDegree i = q) →
    extChar red σ q = ∑ i ∈ I, sectionChar (σ := σ) red d i

include hs in
theorem series : Identity red d σ := by
  have he := funext (ext_eq red d hs)
  have hn := funext (section_eq hs red d)
  have h : Formal.sum (extChar red σ) id Formal.locallyFinite_id = sectionSeries red d σ := by
    rw [he,sectionSeries,hn]
    exact d.character_series (red.extendField L)
  refine ⟨h,?_,?_,d.charDegree_eq (red.extendField L),
    d.charDegree_finite (red.extendField L),fun q I hI => ?_⟩
  · rw [funext (bar_eq red σ),h]
  · rw [funext (tate_eq red σ),h]
  rw [he,hn]
  exact d.extChar_eq (red.extendField L) q I hI

end
end PhaseTwo.GroundCharacter
