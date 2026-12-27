import PhaseTwo.YonedaScalarDerived

/-! # Naturality and scheme conjugation on Yoneda classes under extension of fields -/

namespace PhaseTwo.YonedaScalar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Bar CharTwo.Bar.Resolution CharTwo.Bar.Yoneda
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (G : AffineGroup K A)
    {L : Type} [Field L] [Algebra K L] [CharP L 2]
attribute [local instance] finite_first finite_dist finiteAug

local notation "E" => G.extendField L
local notation "ε" => G.aug
local notation "θ" => AffineGroup.aug (G.extendField L)
local notation "F" => G.scalarDist L
local notation "κ" => G.barChange_semilinear L
local notation "B" => AffineGroup.Dist (G.extendField L)
variable {n : ℕ}
variable (L)

theorem scalar_part (u : L →ₗ[K] K) (x : (G.extendField L).SmallYoneda) :
    G.smallYonedaDerived ((scalar_extends G L).part u x) =
      (G.scalarExt_extends L).part u ((G.extendField L).smallYonedaDerived x) :=
  ((scalar_extends G L).part_natural (G.scalarExt_extends L)
    G.smallYonedaDerived.toAlgHom (G.extendField L).smallYonedaDerived.toAlgHom
    (scalar_derived G L) u x).symm

theorem scalar_action (u : L →ₗ[K] K) (v : (G.extendField L).Dual) (x : G.SmallYoneda) :
    (scalar_extends G L).part u
        ((G.extendField L).finiteYonedaAction.rep.action v (scalar G L x)) =
      G.finiteYonedaAction.rep.action (G.lowerDual L u v) x := by
  apply G.smallYonedaDerived.injective
  rw [scalar_part,(G.extendField L).finiteYonedaAction_rep,scalar_derived,
    G.scalarExt_action,G.finiteYonedaAction_rep]

theorem scalar_coaction (z : G.SmallYoneda) :
    (G.extendField L).finiteYonedaAction.ρ (scalar G L z) =
      (scalar_extends G L).coactionMap A (G.finiteYonedaAction.ρ z) :=
  (scalar_extends G L).coaction_of_part _ _ (scalar_action G L) z

theorem scalar_point {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
    (p : (G.extendField L).SmallYoneda →ₐ[L] R) (g : (G.extendField L).Point R) :
    (scalar_extends G L).point ((G.extendField L).finiteYonedaAction.point p g) =
      G.finiteYonedaAction.point ((scalar_extends G L).point p) (G.restrictPoint L R g) :=
  (scalar_extends G L).point_of_coaction _ _ (scalar_coaction G L) p g

variable {G} {D : Type} [CommRing D] [Algebra K D] [Algebra.FiniteType K D]
    {H : AffineGroup K D}
theorem scalar_natural (f : G.Hom H) (z : H.SmallYoneda) :
    (f.scalarExtension L).pullSmallYoneda (scalar H L z) =
      scalar G L (f.pullSmallYoneda z) := by
  apply (G.extendField L).smallYonedaDerived.injective
  rw [Hom.pullSmallYoneda_derived,scalar_derived,scalar_derived,
    Hom.pullSmallYoneda_derived,Hom.scalarExt_natural]

end
end PhaseTwo.YonedaScalar
