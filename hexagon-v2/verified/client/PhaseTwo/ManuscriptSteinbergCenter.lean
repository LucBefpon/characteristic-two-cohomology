import PhaseTwo.ManuscriptSteinbergCenterProduct

/-! # The geometric center and derived image inputs for the Picard formula -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

variable [IsAlgClosed K] [Algebra.FiniteType K A] {H : AffineGroup K B} {π : H.Hom G}

theorem center_torus (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) : CenterInTorus G := by
  let := hs.domain p
  exact Center.center hs.connected g

theorem image_torus (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (g : Geometry d) (h : (π.point (R := K)).range = _root_.commutator (G.Point K)) :
    DerivedImage π := by
  let := hs.domain p
  exact ⟨h,Center.product g,F.rank,F.T,Center.ground hs.connected g⟩

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
