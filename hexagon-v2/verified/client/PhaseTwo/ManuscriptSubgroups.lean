import PhaseTwo.ManuscriptSubgroupsPower
import PhaseTwo.ManuscriptSubgroupsExhaust

/-! # Corollary 10.3, the split unipotent subgroup and Borel -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

/-- The reduced subgroup of the contracted points is closed, is an
affine space, and meets every geometric unipotent orbit. -/
theorem upper (p : ℕ) [Fact p.Prime] [CharP K p] (g : Geometry d) :
    Upper p (Hull.incl (F.T.rising d.twiceRho)) where
  closed := Hull.immersion _
  space := space g
  power := fun _ _ _ _ u => upper_power p d u
  exhaust := fun _ _ _ _ x hx => exhaust g x hx

end
end PhaseTwo.ManuscriptSubgroups
