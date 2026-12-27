import PhaseTwo.ManuscriptGorensteinSimple
import PhaseTwo.NormalizeLevi

/-!
# Passage to the derived subgroup for the normalized group orbit
-/
namespace PhaseTwo.ManuscriptGorenstein
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open _root_.PhaseTwo.Derived CharTwo.Vertex
variable {H : AffineGroup K B} {π : H.Hom G}

theorem integral_congr (e : B ≃+* C) :
    Nonempty (integralClosure B (FractionRing B) ≃+* integralClosure C (FractionRing C)) := by
  let v : FractionRing B ≃+* FractionRing C := IsFractionRing.ringEquivOfRingEquiv e
  have hi (x : integralClosure B (FractionRing B)) :
      v x.val ∈ integralClosure C (FractionRing C) :=
    IsIntegral.map_of_comp_eq e.toRingHom v.toRingHom
      (RingHom.ext fun b => (IsFractionRing.ringEquivOfRingEquiv_algebraMap e b).symm) x.property
  have hj (y : integralClosure C (FractionRing C)) :
      v.symm y.val ∈ integralClosure B (FractionRing B) :=
    IsIntegral.map_of_comp_eq e.symm.toRingHom v.symm.toRingHom
      (RingHom.ext fun c => (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.symm c).symm) y.property
  exact ⟨⟨⟨fun x => ⟨_,hi x⟩,fun y => ⟨_,hj y⟩,fun x => Subtype.ext (v.symm_apply_apply _),
    fun y => Subtype.ext (v.apply_symm_apply _)⟩,fun x y => Subtype.ext (map_mul v _ _),
    fun x y => Subtype.ext (map_add v _ _)⟩⟩

open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

variable [Algebra.FiniteType K B]

theorem from_quotient (red : G.Reductive) (rh : H.Reductive) (x : Null G) (y : Null H)
    (e : GroupCoord red x ≃ₐ[K] GroupCoord rh y) (h : Gorenstein (orbit_normal rh y)) :
    Gorenstein (orbit_normal red x) := by
  let := group_domain red x
  let := group_domain rh y
  obtain ⟨u,_⟩ := normalization_equiv (group_normalization red x)
  obtain ⟨v,_⟩ := normalization_equiv (group_normalization rh y)
  obtain ⟨q⟩ := integral_congr e.toRingEquiv
  exact gorenstein_equiv (u.symm.toRingEquiv.trans (q.trans v.toRingEquiv)) h

theorem lift (red : G.Reductive) (rh : H.Reductive) (π : H.Hom G)
    (hp : Function.Bijective π.pullI) (x : Null G) :
    ∃ y : Null H, π.point (expPoint rh y).val = (expPoint red x).val := by
  let e := AlgEquiv.ofBijective π.pullI hp
  let p := (atE red x).comp e.symm.toAlgHom
  obtain ⟨y,hy⟩ := (expEquiv rh).surjective (H.involutionPoints p)
  have h : atE rh y = p := by
    change H.involutionPoints.symm (expEquiv rh y) = _
    rw [hy,Equiv.symm_apply_apply]
  refine ⟨y,?_⟩
  ext z
  let t := Inversion.restrict G.σ z
  change (atE rh y) (π.pullI t) = atE red x t
  rw [h]
  exact congrArg (atE red x) (e.symm_apply_apply t)

end
end PhaseTwo.ManuscriptGorenstein
