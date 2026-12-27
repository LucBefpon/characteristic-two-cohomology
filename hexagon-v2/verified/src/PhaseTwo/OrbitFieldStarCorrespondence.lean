import PhaseTwo.OrbitFieldStarIsomorphism

/-! Transport of marked simple-root sets along isomorphisms. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {L A B : Type} [Field L] [IsAlgClosed L] [CharP L 2]
    [CommRing A] [CommRing B] [Algebra L A] [Algebra L B]
    [Algebra.FiniteType L A] [Algebra.FiniteType L B]
    {Y : AffineGroup L A} {Z : AffineGroup L B} {F : Y.Flag} {J : Z.Flag}
    {P : Finset F.P} {Q : Finset J.P} {d : F.Data} {b : J.Data}
    {x : Null Y} {y : Null Z} (r : Y.Reductive) (s : Z.Reductive)
open OrbitGroundFace

theorem iso_marks (i : Y.Isomorphism Z)
    (h : ∀ v : Z.Cone, i.hom.pullN v ∈ coneIdeal x ↔ v ∈ coneIdeal y)
    (hp : OppositionStable d P) (hq : OppositionStable b Q)
    (a : FaceConclusion.{0} r d P (lieAct r x) (lieU r x))
    (z : FaceConclusion.{0} s b Q (lieAct s y) (lieU s y)) (u : J.P) :
    i.pullWeights s F J u ∈ P ↔ u ∈ Q := by
  let c := i.matching s F J
  have hs : c.e u ∈ simpleRoots d.roots ↔ u ∈ simpleRoots b.roots := by
    rw [← c.simpleRoots d b,Finset.mem_image]
    exact ⟨fun ⟨v,hv,e⟩ => c.e.injective e ▸ hv,fun hu => ⟨u,hu,rfl⟩⟩
  have hm := iso_support r s i h a z
  rw [detected r d hp,detected s b hq]
  change c.e u ∈ simpleRoots d.roots ∧ _ ↔ _
  rw [hs]
  refine and_congr_right fun hu => ?_
  have he (v : J.P) :
      Lattice.pair (i.pullWeights s F J v) (d.coroot (i.pullWeights s F J u)) =
      Lattice.pair v (b.coroot u) := by
    have hu' := (mem_simpleRoots.mp hu).1
    change Lattice.pair (c.e v) (d.coroot (c.e u)) = _
    rw [c.coroot d b hu',c.pair]
  constructor
  · intro h₁ v hv
    exact (he _).symm.trans (h₁ _ ((hm v).mpr hv))
  intro h₁ v hv
  obtain ⟨v,rfl⟩ := (i.pullWeights s F J).surjective v
  exact (he _).trans (h₁ _ ((hm v).mp hv))

end
end PhaseTwo.OrbitFieldStar
