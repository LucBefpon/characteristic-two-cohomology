import PhaseTwo.CoverUniversalFieldKernelLift

/-!
# Base change on the scheme kernels, compatible with arbitrary lifted maps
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

def compose_iso (e : Y.Isomorphism Z) (d : Z.Isomorphism H) : Y.Isomorphism H where
  hom := d.hom.comp e.hom
  inv := e.inv.comp d.inv
  left := by
    change e.inv.comp ((d.inv.comp d.hom).comp e.hom) = _
    rw [d.left]
    exact e.left
  right := by
    change d.hom.comp ((e.hom.comp e.inv).comp d.inv) = _
    rw [e.right]
    exact d.right

variable {D E R : Type}
    [CommRing D] [Algebra K D] [CommRing E] [Algebra K E] [CommRing R] [Algebra K R]
    {G : AffineGroup K D} {J : AffineGroup K E} {W : AffineGroup K R}
    [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K D]
    [Algebra.FiniteType K E]

open _root_.PhaseTwo.Commutator (group)

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C] [Algebra.FiniteType K R]
    {r : G.Reductive} {s : H.Reductive} {t : J.Reductive}
    {a : Y.Hom (group r)} {b : Z.Hom (group s)} {c : W.Hom (group t)}

open _root_.PhaseTwo.DerivedCover.SchemeKernel (equations)

variable [CharP L 2] {A' B' : Type} [CommRing A'] [Algebra L A'] [CommRing B'] [Algebra L B']
    [Algebra.FiniteType L A'] [Algebra.FiniteType L B']
    {Y' : AffineGroup L A'} {Z' : AffineGroup L B'}
    {a' : Y'.Hom (group (r.extendField L))} {b' : Z'.Hom (group (s.extendField L))}

theorem scalar_kernel_comparison (ha : SchemeCover a) (ha' : SchemeCover a') :
    ∃! k : ((equations a).scheme.extendField L).Isomorphism (equations a').scheme,
      (equations a').incl.comp k.hom =
        (scalarIso ha ha').hom.comp ((equations a).incl.scalarExtension L) := by
  obtain ⟨u,hu⟩ := Commutator.base_change L r
  have h : a'.comp (scalarIso ha ha').hom = u.hom.comp (a.scalarExtension L) := by
    apply (Commutator.closed (r.extendField L)).cancel
    change (projection (r.extendField L) a').comp (scalarIso ha ha').hom =
      ((Commutator.incl (r.extendField L)).comp u.hom).comp (a.scalarExtension L)
    rw [scalarIso_commute,hu,projection,field_comp]
  obtain ⟨e,he⟩ := SchemeKernel.base_change L a
  obtain ⟨d,hd,_⟩ := kernelIso (e := scalarIso ha ha') (d := u) h
  have hk : (equations a').incl.comp (compose_iso e d).hom =
      (scalarIso ha ha').hom.comp ((equations a).incl.scalarExtension L) := by
    change ((equations a').incl.comp d.hom).comp e.hom = _
    rw [hd]
    change (scalarIso ha ha').hom.comp ((equations (a.scalarExtension L)).incl.comp e.hom) = _
    rw [he]
  exact ⟨_,hk,fun _ ht => iso_hom_injective ((equations a').immersion.cancel (ht.trans hk.symm))⟩

def scalarKernelIso (ha : SchemeCover a) (ha' : SchemeCover a') :
    ((equations a).scheme.extendField L).Isomorphism (equations a').scheme :=
  (scalar_kernel_comparison ha ha').exists.choose

theorem scalarKernelIso_commute (ha : SchemeCover a) (ha' : SchemeCover a') :
    (equations a').incl.comp (scalarKernelIso ha ha').hom =
      (scalarIso ha ha').hom.comp ((equations a).incl.scalarExtension L) :=
  (scalar_kernel_comparison ha ha').exists.choose_spec

theorem scalarKernelIso_natural (ha : SchemeCover a) (hb : SchemeCover b)
    (ha' : SchemeCover a') (hb' : SchemeCover b') (f : G.Hom H) :
    (scalarKernelIso hb hb').hom.comp ((derivedKernelLift ha hb.isogeny f).scalarExtension L) =
      (derivedKernelLift ha' hb'.isogeny (f.scalarExtension L)).comp (scalarKernelIso ha ha').hom := by
  apply (equations b').immersion.cancel
  change ((equations b').incl.comp (scalarKernelIso hb hb').hom).comp
      ((derivedKernelLift ha hb.isogeny f).scalarExtension L) =
    ((equations b').incl.comp (derivedKernelLift ha' hb'.isogeny (f.scalarExtension L))).comp
      (scalarKernelIso ha ha').hom
  rw [scalarKernelIso_commute,derivedKernelLift_commute]
  change (scalarIso hb hb').hom.comp (((equations b).incl.scalarExtension L).comp
      ((derivedKernelLift ha hb.isogeny f).scalarExtension L)) =
    (derivedLift ha' hb'.isogeny (f.scalarExtension L)).comp
      ((equations a').incl.comp (scalarKernelIso ha ha').hom)
  rw [← field_comp,derivedKernelLift_commute,field_comp,scalarKernelIso_commute]
  change ((scalarIso hb hb').hom.comp ((derivedLift ha hb.isogeny f).scalarExtension L)).comp
    ((equations a).incl.scalarExtension L) = _
  rw [scalarIso_natural ha hb ha' hb' f]
  rfl

end PhaseTwo.CoverField
