import PhaseTwo.OrbitFieldStarMark

/-! Equivariance and exact stabilizers of the simple-root and weight-face descriptions. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A]
    (red : G.Reductive)
variable [CharP K 2] {F : (G.extendField L).Flag} (d : F.Data)
variable (σ : L ≃ₐ[K] L) (I : coneClosures (red.extendField L))

theorem move_support (a : F.P) :
    star red F σ a ∈ face d (mark red d ((coneLabels red L).move σ I)) ↔
      a ∈ face d (mark red d I) := by
  obtain ⟨_,x,hx,tx⟩ := mark_spec red d I
  obtain ⟨_,y,hy,ty⟩ := mark_spec red d ((coneLabels red L).move σ I)
  have e : translate (coneModel red L) σ (coneIdeal x) = coneIdeal y := by
    rw [← hx,← hy,cone_move]
  exact star_face red d σ e tx ty a

theorem move_mark (b : F.P) :
    star red F σ b ∈ mark red d ((coneLabels red L).move σ I) ↔ b ∈ mark red d I := by
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment (red.extendField L)
    ((HeightConjugate.action G σ).flag F) F
  have h := OrbitGroundFace.align_face (red.extendField L) _ c d (mark_spec red d I).1
    (mark_spec red d ((coneLabels red L).move σ I)).1
  rw [← star_eq red F c] at h
  exact h.mp (move_support red d σ I) b

theorem mark_image :
    (mark red d I).image (star red F σ) = mark red d ((coneLabels red L).move σ I) := by
  ext b
  obtain ⟨a,rfl⟩ := (star red F σ).surjective b
  rw [move_mark,Finset.mem_image]
  exact ⟨fun ⟨c,hc,he⟩ => (star red F σ).injective he ▸ hc,fun ha => ⟨_,ha,rfl⟩⟩

theorem fixes_mark :
    (coneLabels red L).move σ I = I ↔ (mark red d I).image (star red F σ) = mark red d I := by
  rw [mark_image]
  exact (mark red d).injective.eq_iff.symm

theorem fixes_support :
    (coneLabels red L).move σ I = I ↔
    ∀ a, star red F σ a ∈ face d (mark red d I) ↔ a ∈ face d (mark red d I) := by
  obtain ⟨g,⟨c⟩⟩ := Isomorphism.inner_alignment (red.extendField L)
    ((HeightConjugate.action G σ).flag F) F
  have h := OrbitGroundFace.align_face (red.extendField L) _ c d (mark_spec red d I).1
    (mark_spec red d I).1
  rw [← star_eq red F c] at h
  rw [h]
  constructor
  · intro e b
    have h' := move_mark red d σ I b
    rw [e] at h'
    exact h'
  intro he
  apply (mark red d).injective
  ext b
  obtain ⟨a,rfl⟩ := (star red F σ).surjective b
  exact (move_mark red d σ I a).trans (he a).symm

end
end PhaseTwo.OrbitFieldStar
