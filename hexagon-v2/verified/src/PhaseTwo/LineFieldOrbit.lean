import PhaseTwo.PointFieldMaps
import PhaseTwo.LineFieldAbsolute

/-! # Orbit invariance and rescaling for the field of a whole line -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open PointField
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)

theorem field_translate (g : G.Point K) : field red (tr x g) = field red x := by
  rw [field_join,field_join]
  apply iSup_congr
  intro t
  have h : atNull (scale (tr x g) t) =
      (G.coneAction red.smooth).point (atNull (scale x t)) g⁻¹ := by
    have he : atNull (scale (tr x g) t) =
        (atNull (scale x t)).comp ((G.coneAction red.smooth).act g⁻¹) :=
      coneEval_translate red.smooth (scale x t).val (scale x t).property g
        (scale (tr x g) t).property (map_smul (localAd g) t x.val)
    rw [he,AlgebraAction.act,AlgebraAction.point_extend,extend_base,AlgHom.comp_id]
    rfl
  rw [h,forward_act]

theorem field_scale_le (t : K) : field red (scale x t) ≤ field red x := by
  apply field_le
  intro u
  rw [show scale (scale x t) u = scale x (u*t) from Subtype.ext (smul_smul u t x.val)]
  exact point_field_le _ _ _

theorem field_scale (t : K) (ht : t ≠ 0) : field red (scale x t) = field red x := by
  apply le_antisymm (field_scale_le red x t)
  have h := field_scale_le red (scale x t) t⁻¹
  have e : scale (scale x t) t⁻¹ = x := Subtype.ext (inv_smul_smul₀ ht x.val)
  rwa [e] at h

theorem valuewise (E : IntermediateField K (AlgebraicClosure K)) :
    (∃! ψ, Canonical (red.extendField E) (extendNull red E x) ψ) ↔
      ∀ t : K, ∃! y, Paired red ((Algebra.ofId K E).comp (atNull (scale x t))) y := by
  rw [← minimal,field_join,iSup_le_iff]
  exact forall_congr' fun _ => forward_least red _ E

end
end PhaseTwo.LineField
