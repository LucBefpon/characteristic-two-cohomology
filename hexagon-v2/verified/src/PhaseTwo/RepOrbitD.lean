import PhaseTwo.RepMatch
import PhaseTwo.RepKernelTest

/-!
# The first four criteria on arbitrary paired orbits

A dominant equivariant rational map in either direction forces the
positive kernel test in the moving Levi. The canonical bijection
then gives regular maps in both directions on the orbits.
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
open CharTwo.Highest
open Module
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit

theorem orbit_rational_implies_kernel (red : G.Reductive) (x : Null G)
    (h : OrbitRational red x) : FixesKernelAt red x := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨g,hg,w,hn,hw,ho,hp⟩ := exists_unobstructed red d x
  have he := rational_positive red x g hg hn hp h
  let H := moving_group F (expPoint red (tr x g)).val
  obtain ⟨redL,hι,ht,FL,dL,e,z,hpos,hz,hd,hnL⟩ := moving_point red d (tr x g) hn
  have hl := positive_kernel_levi red redL hι z hpos hnL (by rw [hz]; exact he)
  have hf := positive_kernel_dense redL dL z hd hnL hl
  have ht' : subgroupLie F.T.τ.range ≤ (Hull.incl H).tangent.range := by
    rw [Hull.tangent]
    exact lie_mono ht
  apply (fixes_kernel_tr red x g).mp
  apply (fixes_kernel_iff_levi red redL hι _ z hz hd hpos ht' hw ho hn).mpr
  exact (single_point_iff redL hd).mp hf

theorem orbit_rational_iff (red : G.Reductive) (x : Null G) :
    OrbitRational red x ↔ FixesKernelAt red x :=
  ⟨orbit_rational_implies_kernel red x,fun h => Or.inl (paired_rational red x h).1⟩

theorem orbit_rational_both_iff (red : G.Reductive) (x : Null G) :
    OrbitRational red x ↔
      DominantEquivariantRationalMap (groupAction red x) (closureAction red.smooth x.property) ∧
      DominantEquivariantRationalMap (closureAction red.smooth x.property) (groupAction red x) := by
  refine ⟨fun h => ?_,fun h => Or.inl h.1⟩
  obtain ⟨h1,h2,_⟩ := paired_rational red x ((orbit_rational_iff red x).mp h)
  exact ⟨h1,h2⟩

theorem orbit_first_four (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ g : G.Point K, OpenAt F (expPoint red (tr x g)).val ∧
      ∃ w : F.P ≃ₗ[ℤ] F.P, F.Implements (expPoint red (tr x g)).val w.toLinearMap ∧
      WeylInvolution d w ∧ Omega d w = ∅ ∧ (∀ a ∈ d.roots, w a = a ∨ -w a ∈ d.roots) ∧
      let H := moving_group F (expPoint red (tr x g)).val
      ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
        List.TFAE [OrbitRational red x,OrbitIso red x,FixesKernelAt red x,TypeACEtaleCover redL,
          CascadeCorootsMod2Indep redL] := by
  obtain ⟨g,hg,w,hn,hw,ho,hpos,redL,hι,ht,h1,h2⟩ := orbit_kernel_test red d x
  refine ⟨g,hg,w,hn,hw,ho,hpos,redL,hι,ht,?_⟩
  tfae_have 1 ↔ 3 := orbit_rational_iff red x
  tfae_have 2 ↔ 3 := orbit_iso_iff red x
  tfae_have 3 ↔ 4 := h2
  tfae_have 3 ↔ 5 := h1
  tfae_finish


end PhaseTwo.Rep
