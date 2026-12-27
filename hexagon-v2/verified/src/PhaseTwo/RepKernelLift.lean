import PhaseTwo.RepKernel
import PhaseTwo.RepFixedRoot
import PhaseTwo.RepFixedSum
import PhaseTwo.RepExchanged

/-!
# Lifting equality of infinitesimal stabilizers from a moving Levi

Use fixed roots, exchanged roots and the image of the moving Levi.
The vanishing of Ω is essential for the exchanged-root argument.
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

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem anti_weight_range {p : d.RootGroups} (hs : p.RootSpaces)
    (hi : ι.ClosedImmersion) (h : RootPosition d ι dL e w)
    {a : F.P} (ha : a ∈ d.signedRoots) (hm : w a = -a)
    {v : G.lie} (hv : F.T.Weight a v) : v ∈ ι.tangent.range := by
  have haL : e.symm a ∈ dL.signedRoots := by
    rw [h.signed,e.apply_symm_apply]
    exact ⟨ha,hm⟩
  obtain ⟨u,hu,hwt⟩ := dL.signedRoot_exists ⟨e.symm a,haL⟩
  have hwt' : F.T.Weight (e (e.symm a)) (ι.tangent u) := embedded_weight h.matches hwt
  rw [e.apply_symm_apply] at hwt'
  have hne : ι.tangent u ≠ 0 := fun he => hu (ι.inj_tangent hi (he.trans (map_zero _).symm))
  obtain ⟨c,rfl⟩ := hs.multiple (d.signedRoot_ne ⟨a,ha⟩) hwt' hne hv
  exact ⟨c • u,map_smul _ _ _⟩

theorem fixes_kernel_lift (red : G.Reductive) (redL : L.Reductive)
    (hι : IsLevi ι) (z : Null L) (h : RootPosition d ι dL e w)
    (ht : subgroupLie F.T.τ.range ≤ ι.tangent.range)
    (hw : WeylInvolution d w) (ho : Omega d w = ∅)
    (hn : F.Implements (expPoint red (lieImage ι z)).val w.toLinearMap)
    (hL : FixesKernelAt redL z) : FixesKernelAt red (lieImage ι z) := by
  let := red.domain
  obtain ⟨r,hd⟩ := root_structure K G red F d
  let p := r.rootGroups hd
  have hs : p.RootSpaces := r.spaces hd
  let x := lieImage ι z
  let n := (expPoint red x).val
  apply (fixes_kernel_iff_reverse red x).mpr
  intro v hv
  apply LinearMap.mem_ker.mp
  refine fixed_induction r hw hn _ (fun _ hu => fixes_kernel_range red redL hι z hL (ht hu))
    ?_ (fun _ ha _ hu => fixed_root_ad_zero red x hs hd hn ha hu) hv
  intro a ha u hu
  by_cases hm : w a = -a
  · have hr := anti_weight_range hs hι.1 h ha hm hu
    have hnu : localAd n u ∈ ι.tangent.range := by
      obtain ⟨b,rfl⟩ := hr
      have he : n = ι.point (expPoint redL z).val := expPoint_levi redL red ι hι z
      rw [he,← Hom.adjoint_map]
      exact LinearMap.mem_range_self _ _
    apply fixes_kernel_range red redL hι z hL
    · exact Submodule.add_mem _ hr hnu
    exact (mem_diff_kernel n _).mp (diffOp_sq_zero (expPoint red x).property u)
  exact exchanged_ad_zero red x hs hd hw hn ho ha hm hu

theorem fixes_kernel_iff_levi (red : G.Reductive) (redL : L.Reductive)
    (hι : IsLevi ι) (x : Null G) (z : Null L) (hz : lieImage ι z = x)
    (hd : DenseConeOrbit redL z) (h : RootPosition d ι dL e w)
    (ht : subgroupLie F.T.τ.range ≤ ι.tangent.range)
    (hw : WeylInvolution d w) (ho : Omega d w = ∅)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) :
    FixesKernelAt red x ↔ CascadeCorootsMod2Indep redL := by
  subst x
  rw [← single_point_iff redL hd]
  exact ⟨fixes_kernel_descend red redL hι z,
    fixes_kernel_lift red redL hι z h ht hw ho hn⟩


end PhaseTwo.Rep
