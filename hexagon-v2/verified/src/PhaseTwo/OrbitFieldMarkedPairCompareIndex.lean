import PhaseTwo.OrbitFieldMarkedPairIndices

/-! The finite labels compare rational points by conjugacy over a geometric extension. -/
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

theorem index_form (u : Null (G.extendField E)) (i : coneClosures red) :
    coneIndex red E h u = i ↔
      ConeForm (red.extendField E) (coneBase red E i).val (extendNull (red.extendField E) D u) := by
  rw [coneIndex_iff]
  have hf := cone_form (L := D) (red.extendField E) u
  refine ⟨?_,fun hh => hf.eq hh⟩
  intro e
  rwa [e] at hf

theorem cone_index (u : Null (G.extendField E)) (i : coneClosures red) :
    coneIndex red E h u = i ↔ ∃ g,
      extendNull (red.extendField E) D u =
        tr (extendNull (red.extendField E) D (extendNull red E (r.point i))) g := by
  rw [index_form h D,(r.extend E h).orbit_iff,r.extend_point]

theorem group_index (v : Invol (G.extendField E)) (i : coneClosures red) :
    groupIndex red E h v = i ↔
      IsConj (extendPoint D (extendGroup E (r.partner i)).val) (extendPoint D v.val) := by
  have hp := (pair_extend E red _ _).mpr (r.paired i)
  have he := (pair_closed _ _ _).mp ((pair_extend D (red.extendField E) _ _).mpr hp)
  have hv : (expPoint ((red.extendField E).extendField D)
      (extendNull (red.extendField E) D (extendNull red E (r.point i)))).val =
      extendPoint D (extendGroup E (r.partner i)).val := congrArg Subtype.val he
  rw [← hv,← match_iff (red.extendField E),groupIndex_iff,← r.group,group_map]
  have hm := pair_matches _ hp
  rw [Match,show _ = _ from hm]
  exact eq_comm

theorem pair_index {u : Null (G.extendField E)} {v : Invol (G.extendField E)}
    (hp : Pair (red.extendField E) u v) (i : coneClosures red) :
    coneIndex red E h u = i ↔ ∃ g,
      extendNull (red.extendField E) D u =
        tr (extendNull (red.extendField E) D (extendNull red E (r.point i))) g ∧
      extendPoint D v.val = g * extendPoint D (extendGroup E (r.partner i)).val * g⁻¹ := by
  have he := (pair_closed _ _ _).mp ((pair_extend D (red.extendField E) u v).mpr hp)
  rw [index_form h D,(r.extend E h).pair_iff,r.extend_point,r.extend_partner,he]
  rfl

end Representatives

end
end PhaseTwo.OrbitFieldMarkedPair
