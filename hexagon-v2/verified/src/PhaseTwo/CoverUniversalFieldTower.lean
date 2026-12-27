import PhaseTwo.CoverUniversalFieldScalar
import CharTwo.TowerBar

/-!
# Tower compatibility of the derived-cover comparison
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

open _root_.PhaseTwo.Commutator
variable {M D E R : Type} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [CharP K 2] [CharP L 2] [CharP M 2]
    [CommRing D] [Algebra L D] [CommRing E] [Algebra M E] [CommRing R] [Algebra M R]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] [Algebra.FiniteType L D]
    [Algebra.FiniteType M E] [Algebra.FiniteType M R]
    {U : AffineGroup L D} {V : AffineGroup M E} {W : AffineGroup M R}
    {h : H.Reductive} {p : Y.Hom (group h)}
    {q : U.Hom (group (h.extendField L))} {s : V.Hom (group (h.extendField M))}
    {t : W.Hom (group ((h.extendField L).extendField M))}

theorem scalarIso_tower (hp : SchemeCover p) (hq : SchemeCover q)
    (hs : SchemeCover s) (ht : SchemeCover t) :
    (derivedIso hs ht (H.towerIso L M)).hom.comp (scalarIso hp hs).hom =
      (scalarIso hq ht).hom.comp
        (((scalarIso hp hq).hom.scalarExtension M).comp (Y.towerIso L M).hom) := by
  apply projection_cancel (hp.reductive.extendField M) ht.isogeny
  let P := projection h p
  let Q := projection (h.extendField L) q
  let S := projection (h.extendField M) s
  let T := projection ((h.extendField L).extendField M) t
  change (T.comp (derivedLift hs ht.isogeny (H.towerIso L M).hom)).comp (scalarIso hp hs).hom =
    (T.comp (scalarIso hq ht).hom).comp
      (((scalarIso hp hq).hom.scalarExtension M).comp (Y.towerIso L M).hom)
  have hd : T.comp (derivedLift hs ht.isogeny (H.towerIso L M).hom) =
      (H.towerIso L M).hom.comp S := derivedLift_commute hs ht.isogeny _
  have hw : T.comp (scalarIso hq ht).hom = Q.scalarExtension M := scalarIso_commute hq ht
  rw [hd,hw]
  change (H.towerIso L M).hom.comp (S.comp (scalarIso hp hs).hom) =
    ((Q.scalarExtension M).comp ((scalarIso hp hq).hom.scalarExtension M)).comp
      (Y.towerIso L M).hom
  have h₁ : S.comp (scalarIso hp hs).hom = P.scalarExtension M := scalarIso_commute hp hs
  have h₂ : Q.comp (scalarIso hp hq).hom = P.scalarExtension L := scalarIso_commute hp hq
  rw [h₁,← field_comp,h₂]
  exact (Y.tower_natural L M P).symm

end PhaseTwo.CoverField
