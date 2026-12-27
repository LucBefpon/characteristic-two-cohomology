import PhaseTwo.CartanStarAligned
import Extension.FaceData

/-! # Recovering the simple-root index from the entire weight face -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open CharTwo.Extension.FaceData
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra L A]
    [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType L A]
    {Y : AffineGroup L A} {F : Y.Flag} {σ : L ≃ₐ[K] L} (red : Y.Reductive)
    (u : HeightConjugate.Move σ Y) {g : Y.Point L}
    (c : (Isomorphism.inner g).Alignment (u.flag F) F) (d : F.Data)
    {P Q : Finset F.P} (hp : OppositionStable d P) (hq : OppositionStable d Q)


include red

include hp in
theorem detected (b : F.P) :
    b ∈ P ↔ b ∈ simpleRoots d.roots ∧ ∀ a ∈ face d P, Lattice.pair a (d.coroot b) = 0 := by
  refine ⟨fun h => ⟨hp.1 h,fun _ ha => ha.2 b h⟩,?_⟩
  rintro ⟨hb,h⟩
  obtain ⟨r,hd,e,_⟩ := reductive_root_hypotheses d red
  have hδ := deltaFace_mem_face r hd (r.opposes e) hp
  by_contra hn
  have hh := hδ.2 b (Finset.mem_sdiff.mpr ⟨hb,hn⟩)
  have hz := h _ hδ.1
  omega

include hp hq in
theorem congr_face (v : F.P ≃ₗ[ℤ] F.P)
    (hs : ∀ b, v b ∈ simpleRoots d.roots ↔ b ∈ simpleRoots d.roots)
    (hl : ∀ a, v a ∈ d.Λ ↔ a ∈ d.Λ)
    (he : ∀ b ∈ d.roots, ∀ a, Lattice.pair (v a) (d.coroot (v b)) = Lattice.pair a (d.coroot b)) :
    (∀ a, v a ∈ face d Q ↔ a ∈ face d P) ↔ ∀ b, v b ∈ Q ↔ b ∈ P := by
  constructor
  · intro h b
    rw [detected red d hq,detected red d hp,hs]
    refine and_congr_right fun hb => ?_
    have he' := he b (mem_simpleRoots.mp hb).1
    constructor
    · intro hy a ha
      rw [← he']
      exact hy _ ((h a).mpr ha)
    intro hy a ha
    obtain ⟨a,rfl⟩ := v.surjective a
    rw [he']
    exact hy _ ((h a).mp ha)
  intro h a
  rw [mem_face,mem_face,hl]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hy b hb
    rw [← he b (mem_simpleRoots.mp (hp.1 hb)).1]
    exact hy _ ((h b).mpr hb)
  intro hy b hb
  obtain ⟨b,rfl⟩ := v.surjective b
  have hb' := (h b).mp hb
  rw [he b (mem_simpleRoots.mp (hp.1 hb')).1]
  exact hy b hb'

include hp hq in
theorem align_face :
    (∀ a : F.P, c.e.symm a ∈ face d Q ↔ a ∈ face d P) ↔
    ∀ b : F.P, c.e.symm b ∈ Q ↔ b ∈ P := by
  let sep := Y.separating_of_smooth red.smooth
  let r := u.data sep d
  apply congr_face red d hp hq c.e.symm
  · intro b
    have h := c.simpleRoots r d
    change c.e.symm b ∈ simpleRoots d.roots ↔ b ∈ simpleRoots r.roots
    rw [← h,Finset.mem_image]
    exact ⟨fun hb => ⟨_,hb,c.e.apply_symm_apply b⟩,fun ⟨a,ha,e⟩ => by rw [← e,c.e.symm_apply_apply]; exact ha⟩
  · intro a
    rw [← c.lambda r d red,c.e.apply_symm_apply]
    rfl
  intro b hb a
  have h : c.e.symm b ∈ d.roots := by
    rw [← c.root r d,c.e.apply_symm_apply]
    exact hb
  rw [← c.pair,← c.coroot r d h,c.e.apply_symm_apply,c.e.apply_symm_apply]
  rfl

end
end PhaseTwo.OrbitGroundFace
