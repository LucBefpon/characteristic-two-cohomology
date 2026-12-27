import PhaseTwo.CoverUniversalFieldChange

/-!
# The unique scalar comparison of simply connected derived covers

The scalar extension of any chosen ground-field cover is compared with
any independent cover of the extended group. The comparison commutes with
all lifted morphisms.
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

variable [CharP L 2] {A' B' : Type} [CommRing A'] [Algebra L A'] [CommRing B'] [Algebra L B']
    [Algebra.FiniteType L A'] [Algebra.FiniteType L B']
    {Y' : AffineGroup L A'} {Z' : AffineGroup L B'}
    {a' : Y'.Hom (group (r.extendField L))} {b' : Z'.Hom (group (s.extendField L))}

theorem scalar_comparison (ha : SchemeCover a) (ha' : SchemeCover a') :
    ∃! e : (Y.extendField L).Isomorphism Y',
      (projection (r.extendField L) a').comp e.hom = (projection r a).scalarExtension L := by
  let := Commutator.finite r
  let := Commutator.finite (r.extendField L)
  obtain ⟨u,hu⟩ := Commutator.base_change L r
  have h := ha.scalar L (commutator_semisimple r)
  have hx : SchemeCover (u.hom.comp (a.scalarExtension L)) :=
    ⟨h.reductive,central_composite h.reductive (isogeny_of_iso u) h.isogeny,h.simply⟩
  obtain ⟨e,he,_⟩ := hx.compare (commutator_semisimple (r.extendField L)) ha'
  have ht : (projection (r.extendField L) a').comp e.hom = (projection r a).scalarExtension L := by
    change (incl (r.extendField L)).comp (a'.comp e.hom) = ((incl r).comp a).scalarExtension L
    rw [he,field_comp,← hu]
    rfl
  exact ⟨e,ht,fun _ hv => iso_hom_injective
    (projection_cancel h.reductive ha'.isogeny (hv.trans ht.symm))⟩

def scalarIso (ha : SchemeCover a) (ha' : SchemeCover a') :
    (Y.extendField L).Isomorphism Y' :=
  (scalar_comparison ha ha').exists.choose

theorem scalarIso_commute (ha : SchemeCover a) (ha' : SchemeCover a') :
    (projection (r.extendField L) a').comp (scalarIso ha ha').hom =
      (projection r a).scalarExtension L :=
  (scalar_comparison ha ha').exists.choose_spec

theorem scalarIso_natural (ha : SchemeCover a) (hb : SchemeCover b)
    (ha' : SchemeCover a') (hb' : SchemeCover b') (f : G.Hom H) :
    (scalarIso hb hb').hom.comp ((derivedLift ha hb.isogeny f).scalarExtension L) =
      (derivedLift ha' hb'.isogeny (f.scalarExtension L)).comp (scalarIso ha ha').hom :=
  derivedLift_scalar ha hb.isogeny ha' hb'.isogeny f
    (scalarIso_commute ha ha') (scalarIso_commute hb hb')

end PhaseTwo.CoverField
