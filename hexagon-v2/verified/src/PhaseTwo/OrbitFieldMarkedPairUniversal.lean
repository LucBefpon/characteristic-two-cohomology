import PhaseTwo.OrbitFieldMarkedPairCurveIndex
import PhaseTwo.OrbitFieldMarkedPairClassNatural
import PhaseTwo.OrbitFieldMarkedPairCriteria

/-! Universal finite families, independent of the geometric comparison field. -/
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
open UpperField

namespace Representatives
variable {red} (r : Representatives red)

/-- A single finite set of rational marked lines classifies all geometric points
over every algebraically closed field. The conjugating element works simultaneously
for the Lie point, the involution, and every scalar on the line. -/
def Universal : Prop :=
  ∀ (D : Type) [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D],
    (∀ x : Null (G.extendField D), ∃! i : coneClosures red, ∃ g,
      x = tr (extendNull red D (r.point i)) g ∧
      (expPoint (red.extendField D) x).val = g * extendPoint D (r.partner i).val * g⁻¹ ∧
      ∀ t : D, (expPoint (red.extendField D) (scale x t)).val =
        g * (G.restrictPoint D D).symm ((r.curve i).point (linePoint K t)) * g⁻¹) ∧
    ∀ y : Invol (G.extendField D), ∃! i : coneClosures red,
      IsConj (extendPoint D (r.partner i).val) y.val

theorem universal (h : SplitField.Marked G L) : r.Universal := by
  intro D _ _ _ _
  have hD : SplitField.Marked G D := marked red h
  refine ⟨fun x => ?_,r.unique_group hD⟩
  obtain ⟨i,⟨g,hg,hc⟩,hi⟩ := r.unique_curve hD x
  refine ⟨i,⟨g,hg,?_,hc⟩,?_⟩
  · have he := (pair_closed _ _ _).mp ((pair_extend D red _ _).mpr (r.paired i))
    rw [hg]
    exact (expPoint_equivariant _ g _).trans (by rw [he];rfl)
  · rintro j ⟨k,hk,_,h'⟩
    exact hi j ⟨k,hk,h'⟩

theorem dense_label (h : SplitField.Marked G L) :
    ∃! i : coneClosures red, Dense red (r.point i) := by
  obtain ⟨p,_,hp,_⟩ := dense_split red h
  have he := (dense_ideal red p).mp hp
  let i : coneClosures red := ⟨coneIdealAt red p,cone_point red _⟩
  refine ⟨i,(dense_ideal red _).mpr ((r.cone i).trans he),fun j hj => ?_⟩
  exact Subtype.ext ((r.cone j).symm.trans (((dense_ideal red _).mp hj).trans he.symm))

end Representatives

theorem uniform (h : SplitField.Marked G L) :
    Finite (coneClosures red) ∧ ∃ r : Representatives red, r.Universal := by
  obtain ⟨r⟩ := representatives red h
  exact ⟨finite_cone red,r,r.universal h⟩

theorem fixed_family :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ (n : ℕ) (σ : (splitTorus E n).Hom (G.extendField E)),
        (∀ (D : Type) [Field D] [Algebra E D] [CharP D 2] [IsAlgClosed D], SplitMaximal D σ) ∧
        Finite (coneClosures (red.extendField E)) ∧
        ∃ r : Representatives (red.extendField E), r.Universal := by
  obtain ⟨E,hf,hg,n,σ,hs⟩ := fixed_chart red
  have hm := hs (AlgebraicClosure E)
  exact ⟨E,hf,hg,n,σ,hs,uniform (red.extendField E) (L := AlgebraicClosure E)
    ⟨hm.flag (red.extendField E),σ,hm.chart (red.extendField E)⟩⟩

end
end PhaseTwo.OrbitFieldMarkedPair
