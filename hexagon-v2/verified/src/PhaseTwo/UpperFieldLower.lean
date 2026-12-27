import PhaseTwo.UpperFieldSubgroup

/-! # The opposite contracted subgroup over the ground field -/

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

include hs red

theorem Matches.lower_ideal :
    (groundIdeal σ (-d.twiceRho)).map (Scalar.incl K L (Relative.Twist K A)) =
      Hull.ideal (((frobTransport red L).flag F).T.rising (-d.twiceRho)) :=
  ground_hull (hs.chart red) (twist_red red).smooth (-d.twiceRho)

def Matches.lower : G.frobeniusTwist.SubgroupEquations :=
  descend (hs.lower_ideal red d)

theorem Matches.lower_base (S : Type) [CommRing S] [Algebra L S] :
    (((hs.lower red d).incl.scalarExtension L).point (R := S)).range =
      ((Hull.incl (((frobTransport red L).flag F).T.rising (-d.twiceRho))).point (R := S)).range :=
  descend_extension (hs.lower_ideal red d) S

theorem Matches.lower_smooth : (hs.lower red d).scheme.Smooth :=
  descend_smooth (hs.lower_ideal red d) (((frobTransport red L).flag F).T.rising_connected _)

theorem Matches.lower_sep : ((hs.lower red d).scheme.extendField L).separating := by
  let := (hs.lower red d).immersion.finite_type
  exact separating_of_smooth _ (Smooth.extendField (G := (hs.lower red d).scheme) L
    (hs.lower_smooth red d))

theorem Matches.lower_image (x : (G.extendField L).Point L) :
    (G.relativeFrobenius.scalarExtension L).point x ∈
      (((hs.lower red d).incl.scalarExtension L).point (R := L)).range ↔ x ∈ F.Uminus := by
  rw [hs.lower_base red d,Hull.rational _ (Torus.rising_closed _ _),← frob_points red,
    (frobTransport red L).rising F.T (-d.twiceRho), (d.radicals (red.extendField L)).2]
  rfl

end PhaseTwo.UpperField
