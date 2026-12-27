import PhaseTwo.ManuscriptTracePackets
import PhaseTwo.ManuscriptSquaresOrbits

/-!
# Corollary 10.5, including smoothness of all scheme centralizers

The first two clauses concern the actual two evaluation maps.
The last one uses an arbitrary closed immersion of affine groups;
the defining test for a centralizer quantifies over all base changes.
-/
namespace PhaseTwo.ManuscriptSquares
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}

open _root_.PhaseTwo.ManuscriptCentral _root_.PhaseTwo.ManuscriptTrace

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem corollary10_5 (red : G.Reductive) (d : F.Data) :
    (Lie red ↔ AllSmooth G) ∧ (Group red ↔ AllSmooth G) ∧ (d.f = 0 ↔ AllSmooth G) := by
  have h : d.f = 0 ↔ AllSmooth G := ⟨sufficient red,necessary red d⟩
  obtain ⟨hl,hg,_⟩ := square_index red d
  exact ⟨hl.trans h,hg.trans h,h⟩

end
end PhaseTwo.ManuscriptSquares
