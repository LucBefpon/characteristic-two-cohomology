import PhaseTwo.RepStationaryRoots
import PhaseTwo.RepFixedSum

/-!
# A toral test for membership in the normalized group orbit ring

For an open Weyl involution with empty obstruction set, every fixed
direction acts stably on the toral components of a right invariant.
Thus on the zero component all such directions vanish.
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
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}
open _root_.PhaseTwo.DefectGood

variable {p : d.RootGroups} {w : F.P ≃ₗ[ℤ] F.P} {a : A}

theorem orbit_pair_stable (red : G.Reductive) (x : Null G)
    (r : d.RootRank) (hd : d.NoDouble) (hw : WeylInvolution d w)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (ho : Omega d w = ∅)
    (ha : RightFixed (expPoint red x).val a)
    {i : F.P} (h : i ∈ d.signedRoots) {v : G.lie} (hv : F.T.Weight i v) :
    Cartier.field G (diffOp (expPoint red x).val v) ∈
      (toralDiagonal (G.separating_of_smooth red.smooth) d (expPoint red x).val).stableAt a := by
  let := red.domain
  let sep := G.separating_of_smooth red.smooth
  let n := (expPoint red x).val
  have hi : n * n = 1 := by rw [← sq]; exact (expPoint red x).property
  by_cases hm : w i = -i
  · rcases (d.mem_signedRoots _).mp h with hpos|hneg
    · exact negated_stable sep r hd hn hi hpos hm hv ha
    have hwt : F.T.Weight (-i) (localAd n v) := by
      have he : F.T.Weight (w i) (localAd n v) := hn.adjoint hv
      rwa [hm] at he
    have he : diffOp n v = diffOp n (localAd n v) := by
      rw [diffOp_apply,diffOp_apply,← localAd_mul,hi,localAd_one,add_comm]
    rw [he]
    exact negated_stable sep r hd hn hi hneg (by rw [map_neg,hm]) hwt ha
  let p := r.rootGroups hd
  have hs : p.RootSpaces := r.spaces hd
  have hw' := rootVec_weight hs.support.signed p h
  obtain ⟨c,rfl⟩ := hs.multiple (d.signedRoot_ne ⟨i,h⟩) hw' (rootVec_ne hs h) hv
  rw [map_smul,map_smul]
  apply Submodule.smul_mem
  apply (toralDiagonal sep d n).stable_shift_zero a _ (toralWeight n i) (pair_shift n hw')
  exact field_diff_zero red x ha _ (exchanged_square_zero red.smooth hs hd hw hn
    (expPoint red x).property ho h hm)

theorem orbit_fixed_stable (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (ho : Omega d w = ∅)
    (ha : RightFixed (expPoint red x).val a)
    {v : G.lie} (hv : localAd (expPoint red x).val v = v) :
    Cartier.field G v ∈
      (toralDiagonal (G.separating_of_smooth red.smooth) d (expPoint red x).val).stableAt a := by
  let := red.domain
  obtain ⟨r,hd⟩ := root_structure K G red F d
  let p := r.rootGroups hd
  have hs : p.RootSpaces := r.spaces hd
  have hi := (expPoint red x).property
  have hw := weyl_of_normalizer red d hn (inv_eq_of_mul_eq_one_right (by rwa [← sq]))
  let sep := G.separating_of_smooth red.smooth
  let D := toralDiagonal sep d (expPoint red x).val
  apply fixed_induction r hw hn ((D.stableAt a).comap (Cartier.field G)) _ _ _ hv
  · exact fun u hu hf => D.stable_operator a ⟨u,hu,hf⟩
  · exact fun _ h _ hu => orbit_pair_stable red x r hd hw hn ho ha h hu
  exact fun _ h _ hu => fixed_stable sep hs hd hn hi h hu ha

theorem stationary_of_toral (red : G.Reductive) (d : F.Data) (x : Null G)
    (hn : F.Implements (expPoint red x).val w.toLinearMap) (ho : Omega d w = ∅)
    {a : A} (ha : RightFixed (expPoint red x).val a)
    (ht : ∀ i : toralFixed F (expPoint red x).val, Cartier.field G i.val a = 0) :
    a ∈ orbit_normal red x := by
  let D := toralDiagonal (G.separating_of_smooth red.smooth) d (expPoint red x).val
  have hD : D.proj 0 a = a := D.proj_same fun i => by
    change Cartier.field G i.val a = _
    rw [ht i,Pi.zero_apply,zero_smul]
  constructor
  · rw [(group_model red x).stabilizer]
    exact (involution_invariant red.smooth (expPoint red x).property a).mpr ha
  intro v hv
  rw [model_differential red.smooth (group_model red x),atE,involution_kernel] at hv
  have he : Cartier.field G v (D.proj 0 a) = 0 := (orbit_fixed_stable red d x hn ho ha hv).1
  rwa [hD] at he


end PhaseTwo.Rep
