import CharTwo.DerivedBaseChange
import CharTwo.BaseAction

/-! # Change of field on rational conjugation, on self-Ext -/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    (L : Type) [Field L] [Algebra K L] [CharP L 2]

theorem scalarExt_part (u : L →ₗ[K] K) (x : (G.extendField L).H) :
    (G.scalarExt_extends L).part u ((G.extendField L).barExt x) =
      G.barExt ((G.scalarBarH_extends L).part u x) :=
  (G.scalarBarH_extends L).part_natural (G.scalarExt_extends L) G.barExt.toAlgHom
    (G.extendField L).barExt.toAlgHom (fun a => (G.scalarExt_bar L a).symm) u x

theorem scalarExt_action (u : L →ₗ[K] K) (v : (G.extendField L).Dual) (x : G.FirstExt) :
    (G.scalarExt_extends L).part u ((G.extendField L).extAction.rep.action v (G.scalarExt L x)) =
      G.extAction.rep.action (G.lowerDual L u v) x := by
  obtain ⟨a,rfl⟩ := G.barExt.surjective x
  rw [G.scalarExt_bar,ext_action,ext_action,G.scalarExt_part,G.scalarBarH_action]

theorem scalarExt_coaction (x : G.FirstExt) :
    (G.extendField L).extAction.ρ (G.scalarExt L x) =
      (G.scalarExt_extends L).coactionMap A (G.extAction.ρ x) :=
  (G.scalarExt_extends L).coaction_of_part _ _ (G.scalarExt_action L) x

theorem scalarExt_point {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : (G.extendField L).FirstExt →ₐ[L] R) (g : (G.extendField L).Point R) :
    (G.scalarExt_extends L).point ((G.extendField L).extAction.point p g) =
      G.extAction.point ((G.scalarExt_extends L).point p) (G.restrictPoint L R g) :=
  (G.scalarExt_extends L).point_of_coaction _ _ (G.scalarExt_coaction L) p g

end
end CharTwo.AffineGroup

