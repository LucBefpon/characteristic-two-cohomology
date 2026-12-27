import PhaseTwo.RepKernelLift
import PhaseTwo.ACCriterion

/-!
# The single-point test on arbitrary paired orbits

The moving Levi at an open label is extracted inside the given
ambient group. The covering condition is tested for its root datum.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD

open CharTwo.PhaseTwo.AC

theorem moving_kernel_test (red : G.Reductive) (d : F.Data) (x : Null G)
    {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) (ho : Omega d w = ∅)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) :
    let H := moving_group F (expPoint red x).val
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
      (FixesKernelAt red x ↔ CascadeCorootsMod2Indep redL) ∧
      (FixesKernelAt red x ↔ TypeACEtaleCover redL) := by
  intro H
  obtain ⟨redL,hι,ht,_,_,_,z,h,hz,hd,_⟩ := moving_point red d x hn
  have ht' : subgroupLie F.T.τ.range ≤ (Hull.incl H).tangent.range := by
    rw [Hull.tangent]
    exact lie_mono ht
  have he := fixes_kernel_iff_levi red redL hι x z hz hd h ht' hw ho hn
  exact ⟨redL,hι,ht,he,he.trans (independent_iff_typeACEtaleCover redL)⟩

theorem orbit_kernel_test (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ g : G.Point K, OpenAt F (expPoint red (tr x g)).val ∧
      ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements (expPoint red (tr x g)).val w.toLinearMap ∧
      WeylInvolution d w ∧ Omega d w = ∅ ∧ (∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) ∧
      let H := moving_group F (expPoint red (tr x g)).val
      ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
        (FixesKernelAt red x ↔ CascadeCorootsMod2Indep redL) ∧
        (FixesKernelAt red x ↔ TypeACEtaleCover redL) := by
  obtain ⟨g,hg,w,hn,hw,ho,hpos⟩ := exists_unobstructed red d x
  obtain ⟨redL,hι,ht,h1,h2⟩ := moving_kernel_test red d (tr x g) hw ho hn
  exact ⟨g,hg,w,hn,hw,ho,hpos,redL,hι,ht,(fixes_kernel_tr red x g).symm.trans h1,
    (fixes_kernel_tr red x g).symm.trans h2⟩


end PhaseTwo.Rep
