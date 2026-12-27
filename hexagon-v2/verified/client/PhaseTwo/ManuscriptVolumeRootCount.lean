import PhaseTwo.ManuscriptVolumeRootArrows
import PhaseTwo.ManuscriptVolumeRootFrame

/-!
# Counting a frame and the weights outside the cascade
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

abbrev outside (d : F.Data) (J : Finset F.P) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) :=
  (d.roots \ subsystem d J) \ levi_cascade dL e

abbrev Pos (dL : FL.Data) := Fin (finrank K (dL.orbitPsi K).range)
abbrev Tor (dL : FL.Data) := Fin (finrank K (dL.orbitAlpha K).range)
abbrev Idx (d : F.Data) (J : Finset F.P) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P) :=
  ↥(outside d J dL e) ⊕ Pos dL ⊕ Tor dL

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem sub (h : RootPosition d ι dL e w)
    (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    levi_cascade dL e ⊆ d.roots \ subsystem d J := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  change e i ∈ _
  obtain ⟨ha,hw⟩ := (h.positive i).mp (dL.recursion.subset hi)
  refine Finset.mem_sdiff.mpr ⟨ha,fun h' => ?_⟩
  have hh := ((hj _ ha).mpr h').symm.trans hw
  apply ((d.positive _).mp ha).1
  funext j
  have hj' := congrFun hh j
  rw [Pi.neg_apply] at hj'
  exact show e i j = 0 by omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem outside_sum (h : RootPosition d ι dL e w)
    (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    (∑ i : outside d J dL e, i.val) + (∑ a ∈ levi_cascade dL e, a) = deltaFace d J := by
  rw [deltaFace,eq_sub_iff_add_eq,← Finset.attach_eq_univ,Finset.sum_attach
    (outside d J dL e) (fun a => a),outside,Finset.sum_sdiff (sub h hj),
    Finset.sum_sdiff (subsystem_subset d J)]

omit [Algebra.FiniteType K A] in
theorem idx_count (redL : L.Reductive) (hs : d.Signed) (h : RootPosition d ι dL e w)
    (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J) :
    Fintype.card (Idx d J dL e) = p_w d w + a_w w := by
  obtain ⟨_,_,ex,⟨r⟩⟩ := reductive_root_hypotheses dL redL
  have ht : dL.t₀ = a_w w := le_antisymm (moving_rank h)
    (conjugate_bounds (u := w) (w := dL.w₀) (e := e.symm)
      (by intro a; apply e.injective; rw [h.longest,e.apply_symm_apply,e.apply_symm_apply])).2
  have h₁ := Finset.card_sdiff_add_card_eq_card (sub h hj)
  have h₂ := Finset.card_sdiff_add_card_eq_card (subsystem_subset d J)
  have h₃ := count hs hj
  change p_w d w + _ = d.roots.card at h₃
  have hc : (levi_cascade dL e).card = dL.r := by
    rw [levi_cascade,Finset.card_map,ex.rank r.involutive]
  rw [hc] at h₁
  unfold Idx Pos Tor
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,
    Fintype.card_fin,ex.orbit_cascade_rank r.involutive,ht]
  unfold outside
  omega

end
end PhaseTwo.ManuscriptVolume
