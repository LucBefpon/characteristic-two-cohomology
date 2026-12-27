import PhaseTwo.CoverUniversalFieldLift

/-!
# Compatibility of the derived lift with independent choices and scalar extension

The comparison square holds for every compatible choice of the two
comparison maps. They can therefore be chosen independently of the
morphism being lifted.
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

variable {D E R : Type}
    [CommRing D] [Algebra K D] [CommRing E] [Algebra K E] [CommRing R] [Algebra K R]
    {G : AffineGroup K D} {J : AffineGroup K E} {W : AffineGroup K R}
    [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K D]
    [Algebra.FiniteType K E]

open _root_.PhaseTwo.Commutator

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C] [Algebra.FiniteType K R]
    {r : G.Reductive} {s : H.Reductive} {t : J.Reductive}
    {a : Y.Hom (group r)} {b : Z.Hom (group s)} {c : W.Hom (group t)}

section Change
variable {A' B' : Type} [CommRing A'] [Algebra K A'] [CommRing B'] [Algebra K B']
    [Algebra.FiniteType K A'] [Algebra.FiniteType K B']
    {Y' : AffineGroup K A'} {Z' : AffineGroup K B'}
    {a' : Y'.Hom (group r)} {b' : Z'.Hom (group s)}

theorem derivedLift_change (ha : SchemeCover a) (hb : CentralIsogeny b)
    (ha' : SchemeCover a')
    (hb' : CentralIsogeny b') (f : G.Hom H) {e : Y.Hom Y'} {d : Z.Hom Z'}
    (he : (projection r a').comp e = projection r a)
    (hd : (projection s b').comp d = projection s b) :
    d.comp (derivedLift ha hb f) = (derivedLift ha' hb' f).comp e := by
  apply projection_cancel ha.reductive hb'
  change ((projection s b').comp d).comp (derivedLift ha hb f) =
    ((projection s b').comp (derivedLift ha' hb' f)).comp e
  rw [hd,derivedLift_commute,derivedLift_commute]
  change _ = f.comp ((projection r a').comp e)
  rw [he]

end Change

section Extension
variable [CharP L 2]
    {A' B' : Type} [CommRing A'] [Algebra L A'] [CommRing B'] [Algebra L B']
    [Algebra.FiniteType L A'] [Algebra.FiniteType L B']
    {Y' : AffineGroup L A'} {Z' : AffineGroup L B'}
    {a' : Y'.Hom (group (r.extendField L))} {b' : Z'.Hom (group (s.extendField L))}

theorem derivedLift_scalar (ha : SchemeCover a) (hb : CentralIsogeny b)
    (ha' : SchemeCover a')
    (hb' : CentralIsogeny b') (f : G.Hom H)
    {e : (Y.extendField L).Hom Y'} {d : (Z.extendField L).Hom Z'}
    (he : (projection (r.extendField L) a').comp e = (projection r a).scalarExtension L)
    (hd : (projection (s.extendField L) b').comp d = (projection s b).scalarExtension L) :
    d.comp ((derivedLift ha hb f).scalarExtension L) =
      (derivedLift ha' hb' (f.scalarExtension L)).comp e := by
  apply projection_cancel (ha.reductive.extendField L) hb'
  change ((projection (s.extendField L) b').comp d).comp
    ((derivedLift ha hb f).scalarExtension L) =
    ((projection (s.extendField L) b').comp (derivedLift ha' hb' (f.scalarExtension L))).comp e
  rw [hd,← field_comp,derivedLift_commute,field_comp,derivedLift_commute]
  change _ = (f.scalarExtension L).comp ((projection (r.extendField L) a').comp e)
  rw [he]

end Extension

end PhaseTwo.CoverField
