import PhaseTwo.RepJetSquare

/-!
# Moved roots away from the moving Levi

For such a root the sum with its image is a nonzero fixed weight.
If its bracket is nonzero this gives an obstruction root. Empty
obstruction set therefore makes the commutator lift centralize.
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

theorem exchanged_ad_zero (red : G.Reductive) (x : Null G) {p : d.RootGroups}
    (hs : p.RootSpaces) (hd : d.NoDouble) {w : F.P ≃ₗ[ℤ] F.P}
    (hw : WeylInvolution d w) (hn : F.Implements (expPoint red x).val w.toLinearMap)
    (ho : Omega d w = ∅) {a : F.P} (ha : a ∈ d.signedRoots) (hm : w a ≠ -a)
    {v : G.lie} (hv : F.T.Weight a v) :
    G.model.ad x.val (diffOp (expPoint red x).val v) = 0 := by
  have hwt := rootVec_weight hs.support.signed p ha
  have he : G.model.ad (rootVec p a) (rootVec p (w a)) = 0 := by
    by_contra hne
    have hz : a + w a ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h))
    have hsum : a + w a ∈ d.signedRoots := (d.mem_signedRoots _).mpr
      (hs.support _ hz _ hne (ad_weight hwt (rootVec_weight hs.support.signed p (hw.signed_mem ha))))
    have hfix : a + w a ∈ fixedRoots d w := by
      apply Finset.mem_filter.mpr
      refine ⟨hsum,?_⟩
      rw [map_add,hw.involutive a,add_comm]
    have hmem := (mem_Omega_iff_ad_ne_zero hs hd hw hfix).mpr ⟨a,ha,rfl,hne⟩
    rw [ho] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨c,rfl⟩ := hs.multiple (d.signedRoot_ne ⟨a,ha⟩) hwt (rootVec_ne hs ha) hv
  obtain ⟨b,_,hb,_⟩ := obsMap_exchanged_root red.smooth hs hw hn (expPoint red x).property ha
  rw [he,smul_zero] at hb
  rw [map_smul,map_smul,diffOp_ad_zero red x _ hb,smul_zero]


end PhaseTwo.Rep
