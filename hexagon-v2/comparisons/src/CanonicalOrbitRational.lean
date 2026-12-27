import CanonicalOrbitAction
import CanonicalOrbitFinite
import CharTwo.VertexDirectStatement

/-!
# Test-algebra invariance for ordinary Lie orbit normalizations

Pass to the release's rational action in each degree. The comparison
with the dual of the direct limit of Ext is recorded as well.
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

variable {D : ℕ} {j : ℤ} (d : F.Data)

theorem ordinary_finite (h : CanonicalForm (scale red x) (ordinary red x) D j) (q : ℤ) :
    Module.Finite K ((ordinaryIndex red x).space q) := by
  obtain ⟨m,σ,hσ,r,_,hs,_⟩ := h.iso
  exact finite_piece (U := ordinaryIndex red x) (ordinaryGrading red x) hs q

theorem ordinary_stable (i : ℤ) (u : G.Dual) (a : (ordinaryIndex red x).space i) :
    (ringAction red x).rep.action u a.val ∈ (ordinaryIndex red x).space i := by
  refine Representation.stable_of_points (G.separating_of_smooth red.smooth) _ _ ?_ a.property u
  intro g b hb
  rw [AlgebraAction.act_rep]
  exact action_graded red x g i b hb

include d in
theorem rational_shift (h : CanonicalForm (scale red x) (ordinary red x) D j) :
    (action_graded red x).RationalShift D j :=
  (fixed_generator red x d h).scheme (ordinary_finite red x h) (ordinary_stable red x)
    (G.separating_of_smooth red.smooth)

include d in
theorem lowest_line (h : CanonicalForm (scale red x) (ordinary red x) D j) :
    LowestLine (ordinaryIndex red x) D j := by
  let := (normal red x).target
  obtain ⟨w,hw,_⟩ := fixed_generator red x d h
  apply hw.lowest (ordinaryGrading red x)
  intro a ha
  obtain ⟨c,hc⟩ := h.connected a ha
  exact ⟨c,hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩

include d in
theorem direct_shift (h : CanonicalForm (scale red x) (ordinary red x) D j) :
    Direct.Computation (ordinaryGrading red x) (action_graded red x) ∧
    Direct.RationalShift (action_graded red x) D j := by
  obtain ⟨m,σ,hσ,r,_,hs,_⟩ := h.iso
  let := (MvPolynomial.aeval (R := K) r).toRingHom.toAlgebra
  let : Module.Finite (MvPolynomial σ K) (S red x) := hs.finite
  let := IsNoetherianRing.of_finite (MvPolynomial σ K) (S red x)
  exact ⟨Direct.computation _ _,Direct.rational_shift (rational_shift red x d h)⟩

#print axioms CanonicalOrbit.rational_shift
#print axioms CanonicalOrbit.lowest_line
#print axioms CanonicalOrbit.direct_shift

end
end CanonicalOrbit
