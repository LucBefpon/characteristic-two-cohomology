import PhaseTwo.ManuscriptLatePerpendicularCover
import PhaseTwo.ManuscriptLatePerpendicularTables
import PhaseTwo.ManuscriptLateClassicalA

/-! # Theorem 12.6, the four exceptional chart arguments

The A₅ base case is unconditional. A reduced group equation in E₇ or
E₈ would yield one for a simply connected group of type D₆. The
analogous base case for F₄ is B₃.
-/
namespace PhaseTwo.ManuscriptLate.Perpendicular
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.Residual PhaseTwo.Rep PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 1020000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {M : AffineGroup K B} {ι : M.Hom G}
    {F : G.Flag} {D : M.Flag} {d : F.Data} {e : D.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {u : F.P →ₗ[ℤ] D.P} {hu : Function.Surjective u}
    [IsAlgClosed K]
open CharTwo.DegreeTable
variable {r k : ℕ} {R : CartanSystem r} {S : CartanSystem k}
variable [CharP K 2] [Algebra.FiniteType K A]

theorem nonreduced_E6 (red : G.Reductive) (ht : HasType d typeE6) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧ ¬ IsReduced (A ⧸ Inversion.equations G.σ) := by
  refine ⟨(Metric.other_nonreduced red (.E6 ht)).1,fun hr => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,hm,_,⟨ht'⟩,hr'⟩ := descend E6 (to_cover red ht hr)
  exact (Classical.nonreduced_A hm.reductive (by decide) ht').2 hr'

theorem E7_to_D6 (red : G.Reductive) (ht : HasType d typeE7)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) :
    ReducedType K (typeD 6 (by decide)) :=
  descend E7 (to_cover red ht hr)

theorem E8_to_D6 (red : G.Reductive) (ht : HasType d typeE8)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) :
    ReducedType K (typeD 6 (by decide)) :=
  descend E7 (descend E8 (to_cover red ht hr))

theorem F4_to_B3 (red : G.Reductive) (ht : HasType d typeF4)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) :
    ReducedType K (typeB 3) :=
  descend F4 (to_cover red ht hr)

end
end PhaseTwo.ManuscriptLate.Perpendicular
