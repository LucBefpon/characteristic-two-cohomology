import PhaseTwo.UpperFieldHalfTransport
import PhaseTwo.UpperFieldAbsoluteGround
import PhaseTwo.UpperFieldPairCharacter

/-! # The two descended Borel subgroups and their smooth radicals -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField
variable {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
    (hs : Matches F σ) (red : G.Reductive) (d : F.Data)

abbrev reverseFlag {J : AffineGroup K A} (Q : J.Flag) : J.Flag :=
  ⟨Q.rank,Q.T,Q.maximal,Q.minus,Q.plus,Q.negative,Q.positive,by rw [inf_comm,Q.opposite]⟩

include hs red

theorem Matches.lower_upper : Upper (hs.lower red d).incl (reverseFlag F) := by
  refine ⟨hs.lower_sep red d,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := (frobTransport red L).points.surjective z
  refine Iff.trans (hs.lower_image red d x) ?_
  constructor
  · exact fun hx => ⟨x,hx,rfl⟩
  rintro ⟨y,hy,he⟩
  exact (show y = x from (frobTransport red L).points.injective he) ▸ hy

theorem Matches.lower_maximal : MaximalUnipotent (hs.lower red d).incl :=
  (hs.lower_upper red d).ground_maximal red (hs.lower red d).immersion

theorem Matches.upper_pair :
    Decomposes (σ.scalarExtension L) ((hs.subgroup red d).incl.scalarExtension L)
      ((frobTransport red L).flag F).plus := by
  rw [plus_eq red d]
  exact (half_decomposition _ _).transfer (ABReview.closed_scalar L (hs.maximal red).1)
    (ABReview.closed_scalar L (hs.subgroup red d).immersion) (hs.torus_base red)
    (hs.subgroup_base red d)

theorem Matches.lower_pair :
    Decomposes (σ.scalarExtension L) ((hs.lower red d).incl.scalarExtension L)
      ((frobTransport red L).flag F).minus := by
  rw [minus_eq red d]
  exact (half_decomposition _ _).transfer (ABReview.closed_scalar L (hs.maximal red).1)
    (ABReview.closed_scalar L (hs.lower red d).immersion) (hs.torus_base red)
    (hs.lower_base red d)

theorem Matches.upper_normal : Normalizes σ (hs.subgroup red d).incl :=
  (half_normalizes _ _ (hs.torus_base red) (hs.subgroup_base red d)).descend
    (hs.subgroup red d).immersion

theorem Matches.lower_normal : Normalizes σ (hs.lower red d).incl :=
  (half_normalizes _ _ (hs.torus_base red) (hs.lower_base red d)).descend
    (hs.lower red d).immersion

abbrev Matches.plus := (hs.upper_pair red d).subgroup
abbrev Matches.minus := (hs.lower_pair red d).subgroup

theorem Matches.plus_smooth : (hs.plus red d).scheme.Smooth :=
  descend_smooth (hs.upper_pair red d).ground_ideal ((frobTransport red L).flag F).positive.1.2.1

theorem Matches.minus_smooth : (hs.minus red d).scheme.Smooth :=
  descend_smooth (hs.lower_pair red d).ground_ideal ((frobTransport red L).flag F).negative.1.2.1

theorem Matches.upper_radical : (hs.upper_pair red d).injection.UnipotentRadical :=
  (hs.upper_pair red d).unipotent_radical (hs.ground_maximal red d).toSmoothUnipotent
    (hs.upper_normal red d)

theorem Matches.lower_radical : (hs.lower_pair red d).injection.UnipotentRadical :=
  (hs.lower_pair red d).unipotent_radical (hs.lower_maximal red d).toSmoothUnipotent
    (hs.lower_normal red d)

end PhaseTwo.UpperField
