import PhaseTwo.ManuscriptSquares
import PhaseTwo.OrbitMaps

/-!
# Restriction of square equalities to every orbit closure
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
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

open CharTwo.PhaseTwo.AC

theorem restrict {y : B →ₐ[K] K} {z : C →ₐ[K] K} (s : G.Smooth)
    (m : Model X y Y z i) (h : Full X y)
    {D : Type} [CommRing D] [Algebra K D]
    (e : D ≃ₐ[K] X.firstInvariants)
    (hs : (↑(OrbitRow.middle e.toAlgHom).range : Set B) = {b | ∃ a : B, a^2 = b}) :
    Y.lieInvariants = squares K C := by
  rw [← Y.first_eq_lie]
  refine le_antisymm (fun a ha => ?_) Y.squares_le
  obtain ⟨b,hb,rfl⟩ := m.lifts s h a ha
  obtain ⟨v,hv⟩ := e.surjective ⟨b,hb⟩
  have hm : b ∈ (↑(OrbitRow.middle e.toAlgHom).range : Set B) :=
    ⟨v,congrArg Subtype.val hv⟩
  rw [hs] at hm
  obtain ⟨u,rfl⟩ := hm
  exact (mem_squares_iff _).mpr ⟨i u,(map_pow _ u 2).symm⟩

theorem paired (red : G.Reductive) (x : Null G) (hf : d.f = 0) :
    (lieAct red x).lieInvariants = squares K (Coord x.property) ∧
    (groupAction red x).lieInvariants = squares K (GroupCoord red x) := by
  have h := square_index red d
  have hx := cone_full red x
  exact ⟨restrict red.smooth (cone_model red.smooth x.property) hx red.extEvaluation (h.1.mpr hf),
    restrict red.smooth (group_model red x) (group_full red x hx)
      red.tateEvaluation (h.2.1.mpr hf)⟩

end
end PhaseTwo.ManuscriptSquares
