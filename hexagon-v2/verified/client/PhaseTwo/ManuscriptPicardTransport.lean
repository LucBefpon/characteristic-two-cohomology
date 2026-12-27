import PhaseTwo.ManuscriptPicardDerived
import PhaseTwo.ManuscriptPicardBaseChange

/-!
# Retaining the ground field in the comparison with the derived group
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Lattice
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open _root_.PhaseTwo.DerivedCover _root_.PhaseTwo.ManuscriptOrbit.Translation
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}
    {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K} {d : F.Data}

theorem integral_K [IsDomain B] [IsDomain C] (e : B ≃ₐ[K] C) :
    Nonempty (integralClosure B (FractionRing B) ≃ₐ[K] integralClosure C (FractionRing C)) := by
  let v : FractionRing B ≃+* FractionRing C :=
    IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  have hv (b : B) : v (algebraMap B (FractionRing B) b) = algebraMap C (FractionRing C) (e b) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e.toRingEquiv b
  have hi (x : integralClosure B (FractionRing B)) :
      v x.val ∈ integralClosure C (FractionRing C) :=
    IsIntegral.map_of_comp_eq e.toRingEquiv.toRingHom v.toRingHom
      (RingHom.ext fun b => (hv b).symm) x.property
  have hj (y : integralClosure C (FractionRing C)) :
      v.symm y.val ∈ integralClosure B (FractionRing B) :=
    IsIntegral.map_of_comp_eq e.symm.toRingEquiv.toRingHom v.symm.toRingHom
      (RingHom.ext fun c =>
        (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.symm.toRingEquiv c).symm) y.property
  refine ⟨{ toFun := fun x => ⟨_,hi x⟩
            invFun := fun y => ⟨_,hj y⟩
            left_inv := fun x => Subtype.ext (v.symm_apply_apply _)
            right_inv := fun y => Subtype.ext (v.apply_symm_apply _)
            map_mul' := fun x y => Subtype.ext (map_mul v _ _)
            map_add' := fun x y => Subtype.ext (map_add v _ _)
            commutes' := fun c => ?_ }⟩
  apply Subtype.ext
  change v (algebraMap K (FractionRing B) c) = algebraMap K (FractionRing C) c
  rw [IsScalarTower.algebraMap_apply K B (FractionRing B),hv,e.commutes,
    IsScalarTower.algebraMap_apply K C (FractionRing C)]

open _root_.PhaseTwo.Derived _root_.PhaseTwo.Normalize
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.AstraSprint.TheoremD CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Manuscript.Descent

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {y : Null Y} {red : G.Reductive} {x : Null G}

variable {ρ : Y.Hom (Der G)}

theorem transport_K (red : G.Reductive) (x : Null G) (z : Null (Der G))
    (he : IsConj (expPoint red x).val
      ((derIncl G).point (expPoint (derived_reductive red) z).val)) :
    Nonempty (orbit_normal red x ≃ₐ[K] orbit_normal (derived_reductive red) z) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp he
  let rd := derived_reductive red
  let x' := tr x g
  have he' : (derIncl G).point (expPoint rd z).val = (expPoint red x').val :=
    hg.symm.trans (expPoint_equivariant red g x).symm
  let p := ManuscriptGorenstein.quotient_by (derIncl G).pullI (ManuscriptNormal.derived red)
    (groupIdeal red x') (groupIdeal rd z)
    (ManuscriptGorenstein.cover_ideal red rd (derIncl G) (derived_center red) x' z he')
  let := group_domain red x'
  let := group_domain rd z
  obtain ⟨u,_⟩ := normalization_equiv (group_normalization red x')
  obtain ⟨v,_⟩ := normalization_equiv (group_normalization rd z)
  obtain ⟨q⟩ := integral_K p
  let h : orbit_normal red x ≃ₐ[K] orbit_normal red x' := (model_motion red x g).equiv
  exact ⟨h.trans (u.symm.trans (q.trans v))⟩

end PhaseTwo.ManuscriptPicard
