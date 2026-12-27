import PhaseTwo.OrbitFieldMarkedPairOrder

/-! Scalar extension of the finite family, including the maps on all test rings. -/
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

theorem line_ascent (E : Type) [Field E] [Algebra K E] [CharP E 2]
    {x : Null G} {φ : (additiveLine K).Hom G} (hφ : Canonical red x φ) :
    ∃! ψ, Canonical (red.extendField E) (extendNull red E x) ψ := by
  have h := (ground_roots red x).mp ⟨φ,hφ,fun _ h => LineField.unique red x h hφ⟩
  apply (scalars_iff red x E).mpr
  intro a ha
  obtain ⟨u,hu⟩ := h a ha
  exact ⟨algebraMap K E u,by rw [← map_pow,hu,Algebra.algebraMap_self_apply]⟩

namespace Representatives
variable {red} (r : Representatives red)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2] (h : SplitField.Marked G L)

def extend : Representatives (red.extendField E) where
  point j := extendNull red E (r.point ((coneEquiv red E h).symm j))
  partner j := extendGroup E (r.partner ((coneEquiv red E h).symm j))
  curve j := (line_ascent red E (r.canonical ((coneEquiv red E h).symm j))).choose
  paired j := (pair_extend E red _ _).mpr (r.paired _)
  canonical j := (line_ascent red E (r.canonical _)).choose_spec.1
  cone j := by
    rw [← cone_map,r.cone,← coneEquiv_apply red E h,OrderIso.apply_symm_apply]

theorem extend_point (i : coneClosures red) :
    (r.extend E h).point (coneBase red E i) = extendNull red E (r.point i) := by
  change extendNull red E (r.point ((coneEquiv red E h).symm (coneEquiv red E h i))) = _
  rw [OrderIso.symm_apply_apply]

theorem extend_partner (i : coneClosures red) :
    (r.extend E h).partner (coneBase red E i) = extendGroup E (r.partner i) := by
  change extendGroup E (r.partner ((coneEquiv red E h).symm (coneEquiv red E h i))) = _
  rw [OrderIso.symm_apply_apply]

theorem extend_curve (i : coneClosures red) (a : A) :
    ((r.curve i).pull a).map (algebraMap K E) =
      ((r.extend E h).curve (coneBase red E i)).pull ((1 : E) ⊗ₜ[K] a) := by
  have hc := (r.extend E h).canonical (coneBase red E i)
  rw [r.extend_point] at hc
  exact compare_pull red _ E hc (r.canonical i) a

theorem extend_value (i : coneClosures red)
    {R : Type} [CommRing R] [Algebra E R] [Algebra K R] [IsScalarTower K E R] (t : R) :
    (r.curve i).point (linePoint K t) =
      G.restrictPoint E R (((r.extend E h).curve (coneBase red E i)).point (linePoint E t)) :=
  specialize_over (r.extend_curve E h i) t

end Representatives

end
end PhaseTwo.OrbitFieldMarkedPair
