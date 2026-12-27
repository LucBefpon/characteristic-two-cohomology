import PhaseTwo.ManuscriptPicardBruhatCoordinates
import PhaseTwo.ManuscriptPicardBruhatPositive

/-!
# A unipotent with every simple coordinate nonzero has a unique flag
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] {c : OppositeCharts d}

theorem Regular.standard (g : Geometry d) (hr : d.RootRank) (hx : Regular c x)
    (hu : y⁻¹*x*y ∈ F.T.rising d.twiceRho) : y ∈ F.T.half d.twiceRho := by
  obtain ⟨b,hb,n,w,hn,t,ht,rfl⟩ := bruhat g hr y
  have hr' := hx.move g ((F.T.half _).inv_mem hb)
  have hh := stable_half ht hu
  simp only [mul_inv_rev,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] at hh
  have hm : n⁻¹*(b⁻¹*x*b⁻¹⁻¹)*n ∈ F.T.rising d.twiceRho := by
    simp only [inv_inv,mul_assoc]
    exact hh
  have he := positive g hr hn (hr'.in_chamber g hn hm)
  exact (F.T.half _).mul_mem ((F.T.half _).mul_mem hb he) ht

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
