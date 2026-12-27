import PhaseTwo.OrbitFieldStarCorrespondence

/-! Functoriality of the mark for changes of flag, group presentation, and scalar-extension model. -/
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
variable {F : (G.extendField L).Flag} (d : F.Data) (I : coneClosures (red.extendField L))

section
variable {E B : Type} [Field E] [Algebra E L] [CommRing B] [Algebra E B]
    [Algebra.FiniteType E B] {H : AffineGroup E B} (s : H.Reductive)
    {J : (H.extendField L).Flag} (b : J.Data) (M : coneClosures (s.extendField L))
    (i : (G.extendField L).Isomorphism (H.extendField L))
    (h : ∀ v : (H.extendField L).Cone, i.hom.pullN v ∈ I.val ↔ v ∈ M.val)
include h

theorem compare_support (a : J.P) :
    i.pullWeights (s.extendField L) F J a ∈ face d (mark red d I) ↔
      a ∈ face b (mark s b M) := by
  obtain ⟨_,x,hx,tx⟩ := mark_spec red d I
  obtain ⟨_,y,hy,ty⟩ := mark_spec s b M
  rw [hx,hy] at h
  exact iso_support _ _ i h tx ty a

theorem compare_mark (a : J.P) :
    i.pullWeights (s.extendField L) F J a ∈ mark red d I ↔ a ∈ mark s b M := by
  obtain ⟨hp,x,hx,tx⟩ := mark_spec red d I
  obtain ⟨hq,y,hy,ty⟩ := mark_spec s b M
  rw [hx,hy] at h
  exact iso_marks _ _ i h hp hq tx ty a

end

variable {P : (G.extendField L).Flag}

theorem change_flag (b : P.Data) (a : P.P) :
    (Isomorphism.identity _).pullWeights (red.extendField L) F P a ∈ mark red d I ↔
      a ∈ mark red b I := by
  apply compare_mark
  intro v
  change (Hom.id _).pullN v ∈ I.val ↔ v ∈ I.val
  rw [Hom.pullN_id,AlgHom.id_apply]

theorem change_star (σ : L ≃ₐ[K] L) (a : P.P) :
    (Isomorphism.identity _).pullWeights (red.extendField L) F P (star red P σ a) =
    star red F σ ((Isomorphism.identity _).pullWeights (red.extendField L) F P a) := by
  let w := HeightConjugate.action G σ
  obtain ⟨_,⟨c⟩⟩ := Isomorphism.inner_alignment (red.extendField L) (w.flag F) F
  obtain ⟨_,⟨k⟩⟩ := Isomorphism.inner_alignment (red.extendField L) (w.flag P) P
  rw [star_eq red F c,star_eq red P k]
  exact CartanStar.compare_alignments w w (Isomorphism.identity _) (fun _ => rfl)
    (red.extendField L) (red.extendField L) c k a

end
end PhaseTwo.OrbitFieldStar
