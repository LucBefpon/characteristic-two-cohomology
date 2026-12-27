import PhaseTwo.OrbitFieldMarkedPairCompareIndex

/-! Identification over any geometric field uses exactly the original ground curve. -/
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
namespace Representatives
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
variable (r : Representatives red)
    {E : Type} [Field E] [Algebra K E] [CharP E 2] (h : SplitField.Marked G L)
    (D : Type) [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D]
variable [Algebra K D] [IsScalarTower K E D]

theorem curve_index (u : Null (G.extendField E)) (i : coneClosures red) :
    coneIndex red E h u = i ↔ ∃ g,
      extendNull (red.extendField E) D u =
        tr (extendNull (red.extendField E) D (extendNull red E (r.point i))) g ∧
      ∀ t : D, (expPoint ((red.extendField E).extendField D)
        (scale (extendNull (red.extendField E) D u) t)).val =
        g * ((G.extendField E).restrictPoint D D).symm
          ((G.restrictPoint E D).symm ((r.curve i).point (linePoint K t))) * g⁻¹ := by
  rw [index_form h D,(r.extend E h).curve_iff,r.extend_point]
  simp only [r.extend_value E h i,MulEquiv.symm_apply_apply]

theorem curve_conjugate (u : Null (G.extendField E)) :
    let i := coneIndex red E h u
    ∃ g, extendNull (red.extendField E) D u =
        tr (extendNull (red.extendField E) D (extendNull red E (r.point i))) g ∧
      ∀ t : D, (expPoint ((red.extendField E).extendField D)
        (scale (extendNull (red.extendField E) D u) t)).val =
        g * ((G.extendField E).restrictPoint D D).symm
          ((G.restrictPoint E D).symm ((r.curve i).point (linePoint K t))) * g⁻¹ :=
  (r.curve_index h D u _).mp rfl

omit [Algebra K D] [IsScalarTower K E D] in
theorem pair_conjugate {u : Null (G.extendField E)} {v : Invol (G.extendField E)}
    (hp : Pair (red.extendField E) u v) :
    let i := coneIndex red E h u
    ∃ g, extendNull (red.extendField E) D u =
        tr (extendNull (red.extendField E) D (extendNull red E (r.point i))) g ∧
      extendPoint D v.val = g * extendPoint D (extendGroup E (r.partner i)).val * g⁻¹ :=
  (r.pair_index h D hp _).mp rfl

end Representatives

end
end PhaseTwo.OrbitFieldMarkedPair
