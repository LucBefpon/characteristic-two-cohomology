import RealizationPositiveCentralizer

/-! # The usual positive simple pinning suffices for uniqueness

Two negative legs never need to be compared as extra input. Pull back
each simple module, match it on all words, and use the positive
centralizer result to show that the comparison is the identity.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E) (P : Pins E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E') (P' : Pins E')
variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  [Algebra.FiniteType L C] [IsDomain C] (g : Geometry E) (g' : Geometry E')
include g g'

theorem positive_forces_all (i : H.Isomorphism H')
    (h : ∀ t : TorusPoints L F.rank, i.hom.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t))
    (hp : ∀ (j : Construction.Node d) z, i.hom.point ((pinAt e P j).plus.u z) =
      (pinAt e' P' j).plus.u z) (c : Letter d L) :
    i.hom.point (letter e P c) = letter e' P' c := by
  apply simple_separates g'
  intro N _ _ _ W ht f x
  obtain ⟨b,w,hw⟩ := g'.highest ht
  obtain ⟨a,rfl⟩ := e'.wt.surjective b
  have hv := pull_highest e e' W i h hw
  obtain ⟨u,hu,he⟩ := compare_words e P e' P' g g' (W.pullAlong i.hom) W hv
    (pull_simple W i ht) hw ht
  have hc (b : Letter d L) (y : N) :
      u (W.onPoints (i.hom.point (letter e P b)) y) = W.onPoints (letter e' P' b) (u y) := by
    have hh := he [b] y
    rwa [singleton,singleton,pull_action] at hh
  have hi (y : N) : u y = y := by
    refine positive_centralizer e' P' W g' hw ht u.toLinearMap hu ?_ ?_ y
    · intro t z
      have hh := hc (.torus t) z
      rwa [letter,letter,h] at hh
    intro j t z
    have hh := hc (.pos j t) z
    rwa [letter,letter,hp] at hh
  have hx := hc c x
  rw [hi,hi] at hx
  rw [← H'.regular_apply,← H'.regular_apply,W.regular_coeff,W.regular_coeff,hx]

theorem pinned_unique : ∃! i : H.Isomorphism H',
    (∀ t : TorusPoints L F.rank, i.hom.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t)) ∧
    (∀ (j : Construction.Node d) z, i.hom.point ((pinAt e P j).plus.u z) =
      (pinAt e' P' j).plus.u z) := by
  obtain ⟨i,hi,he⟩ := word_isomorphism e P e' P' g g'
  exact ⟨i,⟨fun t => hi (.torus t),fun j z => hi (.pos j z)⟩,
    fun k hk => he k (positive_forces_all e P e' P' g g' k hk.1 hk.2)⟩

#print axioms positive_forces_all
#print axioms pinned_unique
end PhaseTwo.Manuscript.Forms.Comparison
