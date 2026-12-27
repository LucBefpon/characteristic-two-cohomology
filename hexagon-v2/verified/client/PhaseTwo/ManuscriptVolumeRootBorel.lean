import PhaseTwo.ManuscriptVolumeRootHalf
import PhaseTwo.ManuscriptOrbitCascadeCover
import PhaseTwo.ManuscriptOrbitPairs

/-!
# The Borel is transverse to the reduced stabilizer
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem count (hs : d.Signed)
    (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    p_w d w + (subsystem d J).card = d.N := by
  have he : d.roots.filter (fun a => w a = a) = subsystem d J := by
    ext a
    rw [Finset.mem_filter]
    exact ⟨fun h => (hj a h.1).mp h.2, fun h =>
      ⟨subsystem_subset d J h,(hj a (subsystem_subset d J h)).mpr h⟩⟩
  rw [p_w_eq_N_sub_fixed_pos hs,he]
  exact Nat.sub_add_cancel (Finset.card_le_card (subsystem_subset d J))

theorem bound (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    finrank K (subgroupLie (central n) ⊓ subgroupLie F.plus : Submodule K G.lie) ≤
      finrank K (subgroupLie (fixed_torus F n)) + (subsystem d J).card := by
  let := G.finite_lie
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hs : p.RootSpaces := rank.spaces hd
  let v (a : subsystem d J) := (p.root a.val (subsystem_subset d J a.property)).plus.vector
  let U := Submodule.span K (Set.range v)
  let T := subgroupLie (fixed_torus F n)
  have hp := (open_label red d hi hn (open_cell_self ho)).2.2
  have hU (u : G.lie) (hu : u ∈ unipotentLie F d) (hf : localAd n u = u) : u ∈ U := by
    apply d.weightProj_induction
    intro a
    by_cases hz : d.weightProj a u = 0
    · rw [hz]
      exact U.zero_mem
    have ha := positive_support red d hu hz
    have hw := positive_fixed red d hn hu hf hz
    have hj' := (hj _ ha).mp ((hp _ ha).resolve_right (hs.support.signed.asymmetric hw))
    obtain ⟨c,he⟩ := hs.plus a ha _ (d.weightProj_weight a u)
    rw [he]
    exact U.smul_mem c (Submodule.subset_span ⟨⟨a,hj'⟩,rfl⟩)
  have hle : subgroupLie (central n) ⊓ subgroupLie F.plus ≤ T ⊔ U := by
    rintro x ⟨hc,hb⟩
    have hx : localAd n x = x := centralizer_ad hc (Set.mem_singleton _)
    change x ∈ borelLie F at hb
    rw [borelLie_eq_sup red F d] at hb
    obtain ⟨t,ht,u,hu,rfl⟩ := Submodule.mem_sup.mp hb
    have hz : d.weightProj 0 u = 0 := by
      by_contra h
      exact ((d.positive _).mp (positive_support red d hu h)).1 rfl
    have he : d.weightProj 0 (t+u) = t := by
      rw [map_add,d.weightProj_same (F.T.tangent_weight_zero ht),hz,add_zero]
    have ht' : localAd n t = t := by
      have h := normalizer_projection hn d 0 (t+u)
      rwa [hx,map_zero,he,eq_comm] at h
    rw [map_add,ht',add_right_inj] at hx
    have h₁ := positive_directions red hn hi ho hj (upperOn_le red hn hi hj) hu hx
    have hmem : t ∈ subgroupLie (central n) := by
      have h₂ := (subgroupLie (central n)).sub_mem hc (Hull.lie_le inf_le_left h₁.1)
      rwa [add_sub_cancel_right] at h₂
    exact Submodule.mem_sup.mpr
      ⟨t,toral_intersection red d hn hi ho ⟨ht,hmem⟩,u,hU u hu hx,rfl⟩
  have hu : finrank K U ≤ (subsystem d J).card :=
    (finrank_range_le_card (R := K) v).trans_eq (Fintype.card_coe _)
  apply (Submodule.finrank_mono hle).trans
  exact (Nat.le_add_right _ _).trans ((Submodule.finrank_sup_add_finrank_inf_eq T U).le.trans
    (Nat.add_le_add_left hu _))

end
end PhaseTwo.ManuscriptVolume
