import PhaseTwo.ManuscriptOppositionCentral
import PhaseTwo.ManuscriptSteinbergSelf

/-!
# Construction of the geometric root data from the trivial radical

Part of the geometric input to Corollary 10.3 in arbitrary positive characteristic.
-/
namespace PhaseTwo.ManuscriptOpposition
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Torus
open CharTwo.Symbol PhaseTwo.ManuscriptPicard.Unipotent PhaseTwo.Manuscript.Forms
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {r : ℕ} {π : Symbol.Action K (G.Point K) V}

open PhaseTwo.ManuscriptDetect CrossSection.Centralizer

variable [IsAlgClosed K] [Algebra.FiniteType K A] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem criteria (sm : SmoothConnected G) (rad : Radical p G) (T : G.Torus r) (h : T.Maximal) :
    Criteria p T := by
  have adj := adjust p sm T h
  refine ⟨sm,?_,ManuscriptDetect.detects p sm rad adj,borel p sm T h⟩
  intro v hv
  rw [← central_eq T sm h adj rad]
  exact central_lie p sm T hv

theorem geometry (sm : SmoothConnected G) (rad : Radical p G) :
    ∃ (F : G.Flag) (d : F.Data), Geometry d := by
  obtain ⟨r,T,hT⟩ := ManuscriptDetect.exists_maximal G
  obtain ⟨F⟩ := flag_exists T hT (criteria sm rad T hT)
  have hc := CrossSection.self p sm F
  obtain ⟨d⟩ := ManuscriptBound.data_exists p sm F hc
  exact ⟨F,d,ManuscriptBound.geometry p sm d hc⟩

end
end PhaseTwo.ManuscriptOpposition
