import PhaseTwo.C
import PhaseTwo.ConeAll
import PhaseTwo.ConeLinear

/-!
# Graded and scheme-theoretic tangent comparison for Theorem C

At every corresponding point the reduced cone is identified homogeneously.
The map before reduction is bijective on linear forms. It also compares
each pair of lengths separately, in addition to equality of multiplicities.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Symbol
open Orbit _root_.PhaseTwo.Span Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag}

theorem theoremC_graded {red : G.Reductive} {x x₀ : Null G}
    {c : GroupCoord red x →ₐ[K] K} {Lx : Coord x.property →ₐ[K] K}
    (h₀ : c.comp (groupRestrict red x) = (expPoint red x₀).val.eval)
    (hl : Lx.comp (lieRestrict x) = G.model.atVector x₀.val) :
    let m := RingHom.ker c
    let n := RingHom.ker Lx
    IsReduced (Multiplicity.Tangent n) ∧
    ∃ (u : Multiplicity.Tangent m →ₐ[K] Multiplicity.Tangent n) (h : Cone.Comparison u),
      (∀ a, u a = 0 ↔ a^2 = 0) ∧ Function.Bijective (h.onPiece 1) ∧
      (∀ q, h.iso '' (Ideal.Quotient.mk (nilradical (Multiplicity.Tangent m)) ''
        (piece K m q : Set (Multiplicity.Tangent m))) = (piece K n q : Set (Multiplicity.Tangent n))) ∧
      ∀ q : ℕ, Module.length (Coord x.property) (Coord x.property ⧸ n^q) ≤
        Module.length (GroupCoord red x) (GroupCoord red x ⧸ m^q) := by
  let := group_finite red x
  let := lie_finite red x
  obtain ⟨u,h⟩ := Cone.compares h₀ hl
  exact ⟨h.reduced,u,h,h.zero,h.linear (Slice.comparison h₀ hl),h.homogeneous,h.length_le⟩

end
end PhaseTwo
