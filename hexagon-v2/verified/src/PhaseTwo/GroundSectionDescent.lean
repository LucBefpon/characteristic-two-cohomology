import PhaseTwo.GroundSectionPresentation

/-! # Descent of a doubly graded Cartan presentation -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
open CohomologyHeight HeightGraded HeightField
variable [Algebra.FiniteType K A] {U : Increasing K R} {V : Increasing L S}
    {P : G.frobeniusTwist.AlgebraAction U.Gr} {Q : (G.extendField L).AlgebraAction V.Gr}
    {t : (G.extendField L).Smooth} {D : ℕ → Submodule L V.Gr}
    {J : ℕ → Submodule K U.Gr}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}

theorem descend (s : G.Smooth) (b : Base U V e) (p : Presentation t d Q V.grade D)
    (D₀ : d.SectionData) (u : UpperField.Geometric P Q b.theta)
    (hD : ∀ q, extendSpace b.extends_theta (J q) = D q) (hs : UpperField.Matches F σ) :
    Nonempty (Isomorphism d P U.grade J) := by
  let g := fromPresentation b p D₀ u
  obtain ⟨N⟩ := normalization g hs
  refine ⟨present N s ?_ ?_⟩
  · intro m x
    exact (chart_row p m (b.theta x)).trans (b.grade_iff m x)
  intro q x
  refine (p.degree q (Untwist.of L _ (b.theta x))).trans ?_
  change b.theta x ∈ D q ↔ x ∈ J q
  rw [← hD]
  exact mem_ground_extend _ _ _

end
end PhaseTwo.GroundSection
