import PhaseTwo.OrbitFieldLabelsRelative
import PhaseTwo.OrbitFieldLabelsPaired

/-! Exact Galois descent of the two posets and compatibility of the descended correspondence. -/
namespace PhaseTwo.OrbitFieldLabels
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField OrbitFieldStabilizer OrbitFieldMarkedPair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
open OrbitFieldSplit
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive)
variable (E : Type) [Field E] [Algebra K E] [CharP E 2]
variable [FiniteDimensional K E] [IsGalois K E]

theorem cone_base_range (I : coneClosures (red.extendField E)) :
    (∃ J, coneBase red E J = I) ↔ I ∈ (coneLabels red E).fixed := by
  constructor
  · rintro ⟨J,rfl⟩ σ
    exact cone_move_base red E σ J
  intro hi
  have he : ∀ σ, translate (coneModel red E) σ I.val = I.val :=
    fun σ => congrArg Subtype.val (hi σ)
  obtain ⟨J,hj⟩ := (defined_iff (coneModel red E) I.val).mpr he
  have hJ : J ∈ coneClosures red := (cone_base_iff E).mp (hj.symm ▸ I.property)
  exact ⟨⟨J,hJ⟩,Subtype.ext hj⟩

def coneFixed : coneClosures red ≃o (coneLabels red E).fixed :=
  isoOfRange (coneBase red E) _ (cone_base_range red E)

theorem coneFixed_apply (I : coneClosures red) : (coneFixed red E I).val = coneBase red E I := rfl

theorem group_base_range (I : involutionClosures (red.extendField E)) :
    (∃ J, groupBase red E J = I) ↔ I ∈ (groupLabels red E).fixed := by
  constructor
  · rintro ⟨J,rfl⟩ σ
    exact group_move_base red E σ J
  intro hi
  have he : ∀ σ, translate (groupModel red E) σ I.val = I.val :=
    fun σ => congrArg Subtype.val (hi σ)
  obtain ⟨J,hj⟩ := (defined_iff (groupModel red E) I.val).mpr he
  have hJ : J ∈ involutionClosures red := (group_base_iff E).mp (hj.symm ▸ I.property)
  exact ⟨⟨J,hJ⟩,Subtype.ext hj⟩

def groupFixed : involutionClosures red ≃o (groupLabels red E).fixed :=
  isoOfRange (groupBase red E) _ (group_base_range red E)

theorem groupFixed_apply (I : involutionClosures red) : (groupFixed red E I).val = groupBase red E I := rfl

theorem order_fixed (J : involutionClosures red) :
    order (red.extendField E) (groupFixed red E J).val =
      (coneFixed red E (order red J)).val := order_base red E J

end
end PhaseTwo.OrbitFieldLabels
