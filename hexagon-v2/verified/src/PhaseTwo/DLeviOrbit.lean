import PhaseTwo.DLeviCriterion
import PhaseTwo.DerivedCoverLevi

/-! # The unique moving Levi for an arbitrary representative of the open cell -/

namespace PhaseTwo.DLevi
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Rigidity CharTwo.AstraSprint.Levi
open LeviCheck.Position
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A B C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {L : AffineGroup K B}
    [CommRing C] [Algebra K C] [Algebra.FiniteType K C] {M : AffineGroup K C}
    {F : G.Flag} {J : L.Flag} {P : M.Flag} {d : F.Data} {a : J.Data} {b : P.Data}
    {ι : L.Hom G} {μ : M.Hom G} {e : J.P ≃ₗ[ℤ] F.P} {f : P.P ≃ₗ[ℤ] F.P}
open _root_.PhaseTwo.Rep
variable {w : F.P ≃ₗ[ℤ] F.P}
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover


theorem moving (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    let H := moving_group F n
    (Hull.scheme H).Reductive ∧ IsLevi (Hull.incl H) ∧ NegatedRoots d w (Hull.incl H) := by
  obtain ⟨h,hi,_,⟨_,_,_,hp⟩,_⟩ := DerivedCover.at_open_cell red d x hn ho
  exact ⟨h,hi,of_position h hi.1 hp⟩

theorem presentation_iff (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (redL : L.Reductive) (hc : ι.ClosedImmersion) :
    NegatedRoots d w ι ↔ ∀ (R : Type) [CommRing R] [Algebra K R],
      (ι.point (R := R)).range = ((Hull.incl (moving_group F n)).point (R := R)).range := by
  obtain ⟨redH,_,hp⟩ := moving red d x hn ho
  exact images_iff red redL redH hc hp

theorem presentation (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (redL : L.Reductive) (h : NegatedRoots d w ι) :
    let H := moving_group F n
    IsLevi ι ∧ ∃! u : L.Isomorphism (Hull.scheme H),
      (Hull.incl H).comp u.hom = ι ∧ ι.comp u.inv = Hull.incl H := by
  obtain ⟨redH,hi,hp⟩ := moving red d x hn ho
  exact ⟨isLevi red redL redH h hp hi,unique red redL redH h hp⟩


end
end PhaseTwo.DLevi
