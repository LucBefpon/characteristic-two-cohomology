import CanonicalOrbitDuality
import PhaseTwo.ManuscriptVolumeRootAll
import CharTwo.VertexDualityInput

/-!
# Intrinsic action on the canonical line of the ordinary Lie normalization

The two actions are left and right translations on the stationary ring.
In particular a choice of homogeneous parameters need not be G-stable.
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

abbrev ringAction : G.AlgebraAction (S red x) :=
  modelAction (lieAct red x) (atRep x.property) red.smooth

def ordinaryIndex : IndexedAlgebra K (S red x) ℤ where
  space := (ordinaryGrading red x).part
  one c := by rw [map_one,zpow_zero,Units.val_one,one_smul]
  mul := (ordinaryGrading red x).multiply

theorem scale_act (g : G.Point K) (c : Kˣ) (a : S red x) :
    scale red x c ((ringAction red x).act g a) =
      (ringAction red x).act g (scale red x c a) := by
  unfold scale ringAction modelAction
  apply Subtype.ext
  rw [Matches.equiv_apply,stationary_act,stationary_act,Matches.equiv_apply,G.commutesLR]

theorem action_graded : Graded (ordinaryIndex red x) (ringAction red x) := by
  intro g i a ha c
  change ordinary red x i a at ha
  rw [scale_act,ha c,map_smul]

theorem central_trivial (g : G.Point K) (hg : ∀ a, g*a = a*g) (z : S red x) :
    (ringAction red x).act g z = z := by
  have hi (a : G.Point K) : g⁻¹*a = a*g⁻¹ := (Commute.inv_left (show Commute g a from hg a)).eq
  have he : localAd g⁻¹ x.val = x.val := by
    apply Subtype.ext
    apply AffineGroup.Dual.ext
    intro u
    rw [localAd,Hom.tangent_apply]
    apply congrArg x.val.val.lin
    apply G.separating_of_smooth red.smooth
    intro t
    rw [localAd_pull,hi,mul_inv_cancel_right]
  have hz : g⁻¹ ∈ (lieAct red x).stabilizer (atRep x.property) := by
    unfold lieAct
    rw [(cone_model red.smooth x.property).stabilizer,mem_cone_stabilizer_iff]
    exact he
  apply Subtype.ext
  unfold ringAction modelAction
  rw [stationary_act]
  refine Eq.trans ?_ (show G.regularR g⁻¹ z.val = z.val from z.property.1 g⁻¹ hz)
  apply G.separating_of_smooth red.smooth
  intro t
  change G.regular (G.regularL g z.val) t = G.regular (G.regularR g⁻¹ z.val) t
  rw [G.regular_left,G.regular_right,hi]

variable (d : F.Data) {D : ℕ} {j : ℤ}

include d in
theorem fixed (w : Omega (ordinaryIndex red x) D j) (hw : Generates w) (g : G.Point K) :
    (action_graded red x).omegaAction D j g w = w := by
  by_cases hn : w = 0
  · rw [hn,map_zero]
  have hzero : ∀ a ∈ (ordinaryIndex red x).space 0, ∃ c : K, a = c • (1 : S red x) := by
    intro a ha
    obtain ⟨c,hc⟩ := ordinaryConnected red x a ha
    exact ⟨c,hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  obtain ⟨χ,hχ,htr⟩ := hw.character hn hzero (action_graded red x)
  rw [hχ,(d.adjoint_characters red).1 χ (fun t ht => htr t (central_trivial red x t ht)),one_smul]

include d in
theorem fixed_generator (h : CanonicalForm (scale red x) (ordinary red x) D j) :
    (action_graded red x).FixedGenerator D j := by
  let := (normal red x).target
  obtain ⟨w,hw⟩ := canonical_generator (U := ordinaryIndex red x)
    (α := scale red x) (fun _ _ => Iff.rfl) h
  exact ⟨w,hw,fixed red x d w hw⟩

include d in
theorem module_shift (h : CanonicalForm (scale red x) (ordinary red x) D j) :
    (action_graded red x).ModuleShift (ordinaryGrading red x) D j :=
  (fixed_generator red x d h).module_shift (ordinaryGrading red x)

#print axioms CanonicalOrbit.action_graded
#print axioms CanonicalOrbit.central_trivial
#print axioms CanonicalOrbit.fixed_generator
#print axioms CanonicalOrbit.module_shift

end
end CanonicalOrbit
