import PhaseTwo.ManuscriptVolumeRootSpan
import PhaseTwo.ManuscriptVolumeRootBlocks

/-!
# The infinitesimal torus acts trivially on the volume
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

omit [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem axes_vanish (h : RootPosition d ι dL e w) {x : G.lie}
    (hx : x ∈ (dL.orbitAlpha K).ker.map (axes ι FL)) :
    x ∈ subgroupLie F.T.τ.range ∧ ∀ a ∈ levi_cascade dL e, F.T.dChar a x = 0 := by
  obtain ⟨u,hu,rfl⟩ := hx
  have ht := FL.T.orbitAxes_mem u
  refine ⟨LieTranslation.map_torus h.matches ht,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
  change F.T.dChar (e i) (ι.tangent (FL.T.orbitAxes u)) = _
  rw [LieTranslation.map_character h.matches ht,e.symm_apply_apply,FL.T.orbitAxes_char,
    ← dL.cascadeArrows.alpha u ⟨i,hi⟩,LinearMap.mem_ker.mp hu]
  rfl

omit [Algebra.FiniteType K B] in
theorem axis_trace (h : RootPosition d ι dL e w) {x : G.lie}
    (hx : x ∈ (dL.orbitAlpha K).ker.map (axes ι FL))
    (ho : (∑ i : outside d J dL e, i.val) ∈ Submodule.span ℤ (levi_cascade dL e : Set F.P))
    (C : Submodule K G.lie) (p : dL.RootGroups) (q : d.RootGroups)
    (s : Pos dL → (↥dL.cascade → K)) (t : Tor dL → (Fin FL.rank → K)) :
    let v := vec ι q p e J s t
    ∃ M, Represents C v (G.model.ad x ∘ v) M ∧ M.trace = 0 := by
  intro v
  obtain ⟨ht,he⟩ := axes_vanish h hx
  let a := fun i : outside d J dL e => F.T.dChar i.val x
  have hv (i : outside d J dL e) : G.model.ad x (source q J dL e i) = a i • source q J dL e i :=
    F.T.tangent_ad ht (q.root i.val
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp i.property).1).1).plus.vector_weight
  have hr (i : Pos dL) : G.model.ad x (rising ι p (s i)) = 0 := by
    rw [rising,LinearMap.comp_apply,RootGroups.orbitPlus,Fintype.linearCombination_apply,map_sum,map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,map_smul,F.T.tangent_ad ht
      (embedded_weight h.matches (p.member j).plus.vector_weight),
      he (e j.val) (Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩),zero_smul,smul_zero]
  have htor (i : Tor dL) : G.model.ad x (axes ι FL (t i)) = 0 := by
    have hw : F.T.Weight 0 (axes ι FL (t i)) :=
      F.T.tangent_weight_zero (LieTranslation.map_torus h.matches (FL.T.orbitAxes_mem _))
    rw [F.T.tangent_ad ht hw,F.T.dChar_zero ht,zero_smul]
  exact blocks_trace C (G.model.ad x) (source q J dL e)
    (rising ι p ∘ s) (axes ι FL ∘ t) a hv hr htor
    (axis_sum (F := F) F.T ht he (fun i : outside d J dL e => i.val) ho)

end
end PhaseTwo.ManuscriptVolume
