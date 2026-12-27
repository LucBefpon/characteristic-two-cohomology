import PhaseTwo.ManuscriptVolumeRootSpan
import PhaseTwo.ManuscriptVolumeRootBlocks

/-!
# Torus eigenvalues of the orbit volume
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

variable {p : dL.RootGroups} {q : d.RootGroups}
    {s : Pos dL → (↥dL.cascade → K)} {t : Tor dL → (Fin FL.rank → K)}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem rising_weight (h : RootPosition d ι dL e w) {z : TorusPoints K F.rank} {k : K}
    (hz : ∀ a ∈ levi_cascade dL e, (character a z : K) = k) (u : ↥dL.cascade → K) :
    localAd (F.T.τ z) (rising ι p u) = k • rising ι p u := by
  unfold rising
  rw [LinearMap.comp_apply,RootGroups.orbitPlus,Fintype.linearCombination_apply,
    map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,embedded_weight h.matches (p.member i).plus.vector_weight,
    hz (e i.val) (Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩),smul_comm]

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem eigen (h : RootPosition d ι dL e w) {z : TorusPoints K F.rank} {k : K}
    (hz : ∀ a ∈ levi_cascade dL e, (character a z : K) = k)
    (C : Submodule K G.lie) (J : Finset F.P) (p : dL.RootGroups) (q : d.RootGroups)
    (s : Pos dL → (↥dL.cascade → K)) (t : Tor dL → (Fin FL.rank → K)) :
    let v := vec ι q p e J s t
    ∃ M, Represents C v (localAd (F.T.τ z) ∘ v) M ∧
      volumeDet M = (character (∑ i : outside d J dL e, i.val) z : K) *
        k ^ finrank K (dL.orbitPsi K).range := by
  intro v
  let a := fun i : outside d J dL e => (character i.val z : K)
  have hc : Fintype.card (Pos dL) = finrank K (dL.orbitPsi K).range := Fintype.card_fin _
  have hv (i : outside d J dL e) : localAd (F.T.τ z) (source q J dL e i) = a i • source q J dL e i :=
    (q.root i.val (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp i.property).1).1).plus.vector_weight z
  have ht (i : Tor dL) : localAd (F.T.τ z) (axes ι FL (t i)) = axes ι FL (t i) := by
    have hw : F.T.Weight 0 (axes ι FL (t i)) :=
      F.T.tangent_weight_zero (LieTranslation.map_torus h.matches (FL.T.orbitAxes_mem _))
    rw [hw,character_zero,Units.val_one,one_smul]
  obtain ⟨M,hM,he⟩ := blocks_det C (localAd (F.T.τ z)) (source q J dL e)
    (rising ι p ∘ s) (axes ι FL ∘ t) a k hv (fun i => rising_weight (p := p) h hz (s i)) ht
  rw [hc] at he
  have hw : (∏ i, a i) = (character (∑ i : outside d J dL e, i.val) z : K) :=
    prod_char (F := F) (fun i : outside d J dL e => i.val) z
  exact ⟨M,hM,he.trans (congrArg (· * _) hw)⟩

end
end PhaseTwo.ManuscriptVolume
