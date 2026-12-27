import PhaseTwo.FrobeniusActionField
import PhaseTwo.FrobeniusActionRings

/-! # The three cohomology coactions commute with arbitrary field extension -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable [Algebra.FiniteType K A]

theorem derived_change (s : G.Smooth) (x : G.FirstExt) :
    (derived (G := G.extendField L) (s.extendField L)).ρ (G.scalarExt L x) =
      change (G := G) s (G.scalarExt_extends L) ((derived (G := G) s).ρ x) :=
  (change_iff (G := G) s (G.scalarExt_extends L)
    (derived_factor (G := G) s) (derived_factor (G := G.extendField L) (s.extendField L))).mpr
      (G.scalarExt_coaction L) x

theorem bar_change (s : G.Smooth) (x : G.H) :
    (bar (G := G.extendField L) (s.extendField L)).ρ (G.scalarBarH L x) =
      change (G := G) s (G.scalarBarH_extends L) ((bar (G := G) s).ρ x) :=
  (change_iff (G := G) s (G.scalarBarH_extends L)
    (bar_factor (G := G) s) (bar_factor (G := G.extendField L) (s.extendField L))).mpr
      (G.scalarBarH_coaction L) x

theorem tate_change (s : G.Smooth) (x : G.T) :
    (tate (G := G.extendField L) (s.extendField L)).ρ (G.scalarT L x) =
      change (G := G) s (G.scalarT_extends L) ((tate (G := G) s).ρ x) :=
  (change_iff (G := G) s (G.scalarT_extends L)
    (tate_factor (G := G) s) (tate_factor (G := G.extendField L) (s.extendField L))).mpr
      (G.scalarT_coaction L) x

end PhaseTwo.FrobeniusAction
