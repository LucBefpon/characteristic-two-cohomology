import PhaseTwo.ManuscriptVolumeRootCount

/-!
# Directions accounting for all Borel tangents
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

def source (q : d.RootGroups) (J : Finset F.P) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P)
    (i : outside d J dL e) : G.lie :=
  (q.root i.val (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp i.property).1).1).plus.vector

def vec (ι : L.Hom G) (q : d.RootGroups) (p : dL.RootGroups) (e : FL.P ≃ₗ[ℤ] F.P)
    (J : Finset F.P) (s : Pos dL → (↥dL.cascade → K)) (t : Tor dL → (Fin FL.rank → K)) :
    Idx d J dL e → G.lie :=
  Sum.elim (source q J dL e) (Sum.elim (rising ι p ∘ s) (axes ι FL ∘ t))

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] in
theorem upper_image (hι : IsLevi ι) (h : RootPosition d ι dL e w)
    (hq : q.RootSpaces) (hp : p.RootSpaces)
    (a : F.P) (ha : a ∈ d.roots) (hi : a ∈ levi_cascade dL e) :
    (q.root a ha).plus.vector ∈ (rising ι p).range := by
  obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
  let j : ↥dL.cascade := ⟨i,hi'⟩
  have hw : F.T.Weight (e i) (ι.tangent (p.member j).plus.vector) :=
    embedded_weight h.matches (p.member j).plus.vector_weight
  have hn : ι.tangent (p.member j).plus.vector ≠ 0 := by
    intro hz
    exact hp.plus_nonzero (dL.recursion.subset hi') (ι.inj_tangent hι.1 (hz.trans (map_zero _).symm))
  obtain ⟨c,hc⟩ := hq.multiple ((d.positive _).mp ha).1 hw hn (q.root _ ha).plus.vector_weight
  rw [hc]
  apply Submodule.smul_mem
  refine ⟨Pi.single j (1:K),?_⟩
  rw [rising,LinearMap.comp_apply,RootGroups.orbitPlus,Fintype.linearCombination_apply_single,one_smul]

omit [Algebra.FiniteType K B] in
theorem borel_span (red : G.Reductive) (hι : IsLevi ι) (h : RootPosition d ι dL e w)
    (hq : q.RootSpaces) (hp : p.RootSpaces)
    {M : Submodule K G.lie} (ha : (axes ι FL).range ≤ M) (hr : (rising ι p).range ≤ M)
    (hu : subgroupLie (upperOn d J) ≤ M)
    (hv : ∀ i : outside d J dL e, source q J dL e i ∈ M) :
    subgroupLie F.plus ≤ M := by
  change borelLie F ≤ _
  rw [borelLie_eq_sup red F d,unipotentLie_eq_span red F d hq]
  apply sup_le
  · intro v hvt
    obtain ⟨u,hu',rfl⟩ := LieTranslation.lift_torus h.matches hvt
    rw [← FL.T.orbitAxes_range] at hu'
    obtain ⟨x,rfl⟩ := hu'
    exact ha ⟨x,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases hj : i.val ∈ subsystem d J
  · apply hu
    exact (q.root _ i.property).plus.vector_in fun x =>
      Subgroup.subset_closure ⟨i.val,hj,_,x,rfl⟩
  by_cases hi : i.val ∈ levi_cascade dL e
  · exact hr (upper_image hι h hq hp _ i.property hi)
  exact hv ⟨i.val,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨i.property,hj⟩,hi⟩⟩

end
end PhaseTwo.ManuscriptVolume
