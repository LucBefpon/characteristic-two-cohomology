import PhaseTwo.ManuscriptPicardSectionLift

/-!
# A conjugated copy of the upper radical in the unipotent fibre
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace SectionOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions CrossSection

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {p : ℕ}
    {F : G.Flag} {d : F.Data} {D : System d} {i : Fin F.rank}
    {a b : F.P} {u l : List (Fin F.rank)} {x v : G.lie}
    {z : Fin F.rank → K} {f : G.lie →ₗ[K] K}

open CharTwo.PhaseTwo.AC CharTwo.Extension.FaceData
open CharTwo.Symbol.RationalPath
open PhaseTwo.ManuscriptSpringer

open CharTwo.Symbol.Jets
variable {C : Type} [CommRing C] [Algebra K C] {N : AffineGroup K C} {j : N.Hom G}
    {k w : G.Point K}

def radicalPoint (j : N.Hom G) (k : G.Point K) : G.Point C :=
  (base C k)⁻¹ * j.point N.generic * base C k

theorem radical_at (j : N.Hom G) (k : G.Point K) (u : N.Point R) :
    Point.extend u.eval (radicalPoint j k) = (base R k)⁻¹ * j.point u * base R k := by
  rw [radicalPoint,map_mul,map_mul,map_inv,extend_base]
  rfl

theorem radical_ground (j : N.Hom G) (k : G.Point K) (u : N.Point K) :
    Point.extend u.eval (radicalPoint j k) = k⁻¹ * j.point u * k :=
  radical_at _ _ _

theorem radical_on [Algebra.FiniteType K A] [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Upper p j) (k : G.Point K) : On p (radicalPoint j k) := by
  let := h.closed.finite_type
  let := h.space.group.domain p
  apply (on_iff _ _).mpr
  intro a ha
  apply CharTwo.Projective.test_zero K
  intro f
  let u : N.Point K := ⟨f⟩
  change (Point.extend u.eval (radicalPoint j k)).eval a = 0
  rw [radical_ground]
  apply ha K
  simpa only [inv_inv] using ((h.power K u).map j).conjugate k⁻¹

theorem base_constant (x : G.Point K) :
    Point.extend (Incidence.constant K K) x = base (Trunc K 2) x := rfl

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
