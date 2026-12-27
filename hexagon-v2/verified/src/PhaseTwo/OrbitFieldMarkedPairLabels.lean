import PhaseTwo.OrbitFieldMarkedPairCompare

/-! A single finite family of ground representatives works for every geometric orbit. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)

theorem unique_label (h : SplitField.Marked G L) (x : Null (G.extendField L)) :
    ∃! i : coneClosures red, ConeForm red i.val x := by
  obtain ⟨p,_,_,_,hf⟩ := (marked_reps red h x).forms
  exact ⟨⟨coneIdealAt red p,cone_point red _⟩,hf.cone,
    fun _ hk => Subtype.ext (hk.eq hf.cone)⟩

namespace Representatives
variable {red} (r : Representatives red) (h : SplitField.Marked G L)

include h

theorem unique_orbit (x : Null (G.extendField L)) :
    ∃! i : coneClosures red, ∃ g, x = tr (extendNull red L (r.point i)) g := by
  simpa only [← r.orbit_iff] using unique_label red h x

theorem unique_pair (x : Null (G.extendField L)) :
    ∃! i : coneClosures red, ∃ g, x = tr (extendNull red L (r.point i)) g ∧
      (expPoint (red.extendField L) x).val = g * extendPoint L (r.partner i).val * g⁻¹ := by
  simpa only [← r.pair_iff] using unique_label red h x

theorem unique_curve (x : Null (G.extendField L)) :
    ∃! i : coneClosures red, ∃ g, x = tr (extendNull red L (r.point i)) g ∧
      ∀ t : L, (expPoint (red.extendField L) (scale x t)).val =
        g * (G.restrictPoint L L).symm ((r.curve i).point (linePoint K t)) * g⁻¹ := by
  simpa only [← r.curve_iff] using unique_label red h x

theorem unique_group (y : Invol (G.extendField L)) :
    ∃! i : coneClosures red, IsConj (extendPoint L (r.partner i).val) y.val := by
  obtain ⟨x,hx⟩ := (expEquiv (red.extendField L)).surjective y
  change expPoint _ x = y at hx
  rw [← hx]
  simpa only [← r.form_iff] using unique_label red h x

end Representatives

end
end PhaseTwo.OrbitFieldMarkedPair
