import PhaseTwo.CoverUniversalFieldKernelScalar

/-!
# Scalar tower compatibility on the represented kernels
-/

noncomputable section
namespace PhaseTwo.CoverField
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open _root_.PhaseTwo.DerivedCover Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K L A B C : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {H : AffineGroup K A} {Y : AffineGroup K B} {Z : AffineGroup K C}
    {π : Y.Hom H} {ρ : Z.Hom H}

open _root_.PhaseTwo.Commutator (group)
open _root_.PhaseTwo.DerivedCover.SchemeKernel (equations)
variable {M D E R : Type} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CharP K 2] [CharP L 2] [CharP M 2]
    [CommRing D] [Algebra L D] [CommRing E] [Algebra M E] [CommRing R] [Algebra M R]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType L D]
    [Algebra.FiniteType M E] [Algebra.FiniteType M R]
    {U : AffineGroup L D} {V : AffineGroup M E} {W : AffineGroup M R}
    {h : H.Reductive} {p : Y.Hom (group h)}
    {q : U.Hom (group (h.extendField L))} {s : V.Hom (group (h.extendField M))}
    {t : W.Hom (group ((h.extendField L).extendField M))}


theorem scalarKernelIso_tower (hp : SchemeCover p) (hq : SchemeCover q)
    (hs : SchemeCover s) (ht : SchemeCover t) :
    (derivedKernelLift hs ht.isogeny (H.towerIso L M).hom).comp (scalarKernelIso hp hs).hom =
      (scalarKernelIso hq ht).hom.comp (((scalarKernelIso hp hq).hom.scalarExtension M).comp
        ((equations p).scheme.towerIso L M).hom) := by
  apply (equations t).immersion.cancel
  let i := (equations p).incl
  let k := ((equations p).scheme.towerIso L M).hom
  change ((equations t).incl.comp (derivedKernelLift hs ht.isogeny (H.towerIso L M).hom)).comp
      (scalarKernelIso hp hs).hom =
    ((equations t).incl.comp (scalarKernelIso hq ht).hom).comp
      (((scalarKernelIso hp hq).hom.scalarExtension M).comp k)
  rw [derivedKernelLift_commute,scalarKernelIso_commute]
  change (derivedLift hs ht.isogeny (H.towerIso L M).hom).comp
      ((equations s).incl.comp (scalarKernelIso hp hs).hom) =
    (scalarIso hq ht).hom.comp
      ((((equations q).incl.scalarExtension M).comp
        ((scalarKernelIso hp hq).hom.scalarExtension M)).comp k)
  rw [scalarKernelIso_commute,← field_comp,scalarKernelIso_commute,field_comp]
  change ((derivedIso hs ht (H.towerIso L M)).hom.comp (scalarIso hp hs).hom).comp
      (i.scalarExtension M) =
    (scalarIso hq ht).hom.comp (((scalarIso hp hq).hom.scalarExtension M).comp
      (((i.scalarExtension L).scalarExtension M).comp ((equations p).scheme.towerIso L M).hom))
  rw [scalarIso_tower hp hq hs ht,tower_natural]
  rfl

end PhaseTwo.CoverField
