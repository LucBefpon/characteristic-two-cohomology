import PhaseTwo.ManuscriptPicardContract
import PhaseTwo.ManuscriptVolumeRootContract

/-! # Corollary 10.3 for every normalized Lie orbit closure -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open Polynomial
open scoped Classical Polynomial nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R L : Type} [Field K] [CommRing R] [Algebra K R]
    [Field L] [Algebra R L] [IsFractionRing R L]

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood

variable {A : Type} [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive} {x : Null G}

theorem lie (red : G.Reductive) (x : Null G) :
    letI := (ManuscriptVolume.normal red x).target
    Subsingleton (ClassGroup (ManuscriptVolume.S red x)) := by
  let := (ManuscriptVolume.normal red x).target
  let := (ManuscriptVolume.normal red x).normal
  obtain ⟨f,h₁,h₀,_⟩ := ManuscriptVolume.contract red x
  exact contract f h₁ h₀

end PhaseTwo.ManuscriptPicard
