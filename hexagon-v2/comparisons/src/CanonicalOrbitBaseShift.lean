import CanonicalOrbitBaseAction
import CanonicalOrbitRational

/-!
# The rational canonical line on the first-invariant base

Use the original cone grading. The generator is in degree d(deltaFace),
before the relative map that lowers the degree on the normalization.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.TheoremD
open CharTwo.AstraSprint.Lines (Null)
open CharTwo.AstraSprint.Levi CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.OrbitAndOrdinary
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData CharTwo.Extension
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart _root_.PhaseTwo.ManuscriptVolume
open _root_.PhaseTwo.OrbitFieldStabilizer
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (x : Null G)

open CharTwo.Vertex.Duality (Degree)
open CharTwo.ExtensionA204.FaceAndDoubleRees

variable {d : F.Data} {J : Finset F.P}

theorem base_shift (hj : OppositionStable d J)
    (hs : FaceConclusion.{0} red d J (lieAct red x) (lieU red x)) :
    let U := baseIndex red x
    let L : Internal U := PhaseTwo.ManuscriptVolume.grading red x
    let D := D_J d J
    let e := d.degree (deltaFace d J)
    (base_graded red x).FixedGenerator D e ∧
    (base_graded red x).RationalShift D e ∧
    (base_graded red x).ModuleShift L D e ∧
    LowestLine U D e := by
  intro U L D e
  let := hs.ring.domain
  obtain ⟨m,σ,_,r,_,hb,_,v,hv⟩ := base_parameters red x hj hs
  have hf : (base_graded red x).FixedGenerator D e :=
    ⟨v,hv,base_fixed (d := d) red x hv⟩
  have hf' : ∀ i, Module.Finite K (U.space i) := finite_piece (U := U) L hb
  have hsep := G.separating_of_smooth red.smooth
  refine ⟨hf,hf.scheme hf' ?_ hsep,hf.module_shift L,hv.lowest L ?_⟩
  · intro i u a
    refine Representation.stable_of_points hsep _ _ ?_ a.property u
    intro g b h
    rw [AlgebraAction.act_rep]
    exact base_graded red x g i b h
  intro b h
  obtain ⟨c,hc⟩ := ordinaryConnected red x _ (scale_part h)
  exact ⟨c,incl_inj red x (by rw [map_smul,map_one,← Algebra.algebraMap_eq_smul_one,hc])⟩

#print axioms CanonicalOrbit.base_shift

end
end CanonicalOrbit
