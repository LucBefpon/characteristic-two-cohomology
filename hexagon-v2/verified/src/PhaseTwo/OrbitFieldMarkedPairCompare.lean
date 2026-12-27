import PhaseTwo.OrbitFieldMarkedPairRepresentatives

/-! The orbit label can be tested by either point or by the full canonical line. -/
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
variable (r : Representatives red) (i : coneClosures red)

theorem form_iff :
    ConeForm red i.val x ↔
      IsConj (extendPoint L (r.partner i).val) (expPoint (red.extendField L) x).val := by
  have hm : GroupForm red ((order red).symm i).val (extendNull red L (r.point i)) :=
    (r.forms i).group
  have he := (pair_closed _ _ _).mp ((pair_extend L red _ _).mpr (r.paired i))
  have hp : (expPoint (red.extendField L) (extendNull red L (r.point i))).val =
      extendPoint L (r.partner i).val := congrArg Subtype.val he
  rw [← hp]
  constructor
  · intro h
    apply group_conjugate (red.extendField L) (expPoint _ _) (expPoint _ _)
    exact hm.symm.trans h.partner
  intro h
  have hh : GroupForm red ((order red).symm i).val x :=
    hm.trans (Normalize.ideal_conjugate (red.extendField L) h)
  simpa only [OrderIso.apply_symm_apply] using
    (group_match red ((order red).symm i) x).mp hh

theorem orbit_iff :
    ConeForm red i.val x ↔ ∃ g, x = tr (extendNull red L (r.point i)) g := by
  rw [r.form_iff i,isConj_iff]
  have he := (pair_closed _ _ _).mp ((pair_extend L red _ _).mpr (r.paired i))
  have hp : (expPoint (red.extendField L) (extendNull red L (r.point i))).val =
      extendPoint L (r.partner i).val := congrArg Subtype.val he
  rw [← hp]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,(expEquiv (red.extendField L)).injective (Subtype.ext ?_)⟩
    exact hg.symm.trans (expPoint_equivariant _ g _).symm
  rintro ⟨g,rfl⟩
  exact ⟨g,(expPoint_equivariant _ g _).symm⟩

theorem pair_iff :
    ConeForm red i.val x ↔ ∃ g, x = tr (extendNull red L (r.point i)) g ∧
      (expPoint (red.extendField L) x).val = g * extendPoint L (r.partner i).val * g⁻¹ := by
  rw [r.orbit_iff i]
  refine ⟨?_,fun ⟨g,hg,_⟩ => ⟨g,hg⟩⟩
  rintro ⟨g,rfl⟩
  have he := (pair_closed _ _ _).mp ((pair_extend L red _ _).mpr (r.paired i))
  exact ⟨g,rfl,(expPoint_equivariant _ g _).trans (by rw [he]; rfl)⟩

theorem curve_iff :
    ConeForm red i.val x ↔ ∃ g, x = tr (extendNull red L (r.point i)) g ∧
      ∀ t : L, (expPoint (red.extendField L) (scale x t)).val =
        g * (G.restrictPoint L L).symm ((r.curve i).point (linePoint K t)) * g⁻¹ := by
  rw [r.orbit_iff i]
  refine ⟨?_,fun ⟨g,hg,_⟩ => ⟨g,hg⟩⟩
  rintro ⟨g,rfl⟩
  refine ⟨g,rfl,fun t => ?_⟩
  change CharTwo.AstraSprint.Lines.line _ _ _ = _
  rw [line_translate,(canonical_geometric_iff red _ L _).mp (r.canonical i),MulEquiv.symm_apply_apply]

end Representatives

end
end PhaseTwo.OrbitFieldMarkedPair
