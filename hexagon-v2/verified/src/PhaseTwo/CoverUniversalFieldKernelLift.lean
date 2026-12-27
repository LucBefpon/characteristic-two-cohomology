import PhaseTwo.CoverUniversalFieldKernel

/-!
# The maps on the scheme kernels of the simply connected derived covers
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

open _root_.PhaseTwo.Commutator (group)

variable [Algebra.FiniteType K B] [Algebra.FiniteType K C] [Algebra.FiniteType K R]
    {r : G.Reductive} {s : H.Reductive} {t : J.Reductive}
    {a : Y.Hom (group r)} {b : Z.Hom (group s)} {c : W.Hom (group t)}

open _root_.PhaseTwo.DerivedCover.SchemeKernel (equations)

def derivedKernelLift (ha : SchemeCover a) (hb : CentralIsogeny b) (f : G.Hom H) :
    (equations a).scheme.Hom (equations b).scheme :=
  kernelMap (derivedLift_over ha hb f)

theorem derivedKernelLift_commute (ha : SchemeCover a) (hb : CentralIsogeny b) (f : G.Hom H) :
    (equations b).incl.comp (derivedKernelLift ha hb f) =
      (derivedLift ha hb f).comp (equations a).incl := kernelMap_commute _

theorem derivedKernelLift_id (ha : SchemeCover a) :
    derivedKernelLift ha ha.isogeny (Hom.id G) = Hom.id (equations a).scheme := by
  apply (equations a).immersion.cancel
  rw [derivedKernelLift_commute,derivedLift_id]
  rfl

theorem derivedKernelLift_comp (ha : SchemeCover a) (hb : SchemeCover b) (hc : CentralIsogeny c)
    (f : G.Hom H) (g : H.Hom J) :
    derivedKernelLift ha hc (g.comp f) =
      (derivedKernelLift hb hc g).comp (derivedKernelLift ha hb.isogeny f) := by
  apply (equations c).immersion.cancel
  rw [derivedKernelLift_commute,derivedLift_comp ha hb]
  change _ = ((equations c).incl.comp (derivedKernelLift hb hc g)).comp
    (derivedKernelLift ha hb.isogeny f)
  rw [derivedKernelLift_commute]
  change _ = (derivedLift hb hc g).comp ((equations b).incl.comp (derivedKernelLift ha hb.isogeny f))
  rw [derivedKernelLift_commute]
  rfl

theorem derivedKernelLift_iso (ha : SchemeCover a) (hb : SchemeCover b) (e : G.Isomorphism H) :
    ∃! k : (equations a).scheme.Isomorphism (equations b).scheme,
      (equations b).incl.comp k.hom = (derivedIso ha hb e).hom.comp (equations a).incl := by
  let d : (group r).Isomorphism (group s) :=
    { hom := derivedMap r s e.hom
      inv := derivedMap s r e.inv
      left := by rw [← derivedMap_comp,e.left,derivedMap_id]
      right := by rw [← derivedMap_comp,e.right,derivedMap_id] }
  exact kernelIso (e := derivedIso ha hb e) (d := d) (derivedLift_over ha hb.isogeny e.hom)

end PhaseTwo.CoverField
