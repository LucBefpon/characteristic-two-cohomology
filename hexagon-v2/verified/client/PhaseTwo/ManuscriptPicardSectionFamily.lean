import PhaseTwo.ManuscriptPicardSectionStage

/-!
# A regular family of conjugates with independent simple-root rescalings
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

def still (D : System d) (y : G.Point R) : Stage D →ₐ[K] R :=
  (axesPair D).join y.eval ((Algebra.ofId K R).comp (SplitMap.eval K (1 : TorusPoints K F.rank)))

theorem still_origin (D : System d) (y : G.Point R) (a : R →ₐ[K] K)
    (he : Point.extend a y = 1) : a.comp (still D y) = inputs D 1 1 := by
  rw [still,(axesPair D).natural,inputs]
  have h : a.comp y.eval = (1 : G.Point K).eval := congrArg Point.eval he
  rw [h]
  congr 1
  exact AlgHom.ext fun _ => a.commutes _

namespace Rotation
variable (r : Rotation D)

def first (D : System d) : G.Point (Stage D) := ⟨(axesPair D).left⟩

def second (k : G.Point K) : G.Point (Stage D) := Point.extend (axesPair D).right (r.turn k)

def family (w : G.Point K) : G.Point (Stage D) := first D * r.second w * (first D)⁻¹

theorem first_at (y : G.Point K) (s : TorusPoints K F.rank) :
    Point.extend (inputs D y s) (first D) = y := Point.ext ((axesPair D).first _ _)

theorem second_at (k y : G.Point K) (s : TorusPoints K F.rank) :
    Point.extend (inputs D y s) (r.second k) = Point.extend (SplitMap.eval K s) (r.turn k) := by
  rw [second,Point.extend_extend,inputs,(axesPair D).second]

theorem first_still (D : System d) (y : G.Point R) : Point.extend (still D y) (first D) = y :=
  Point.ext ((axesPair D).first _ _)

theorem second_still (k : G.Point K) (y : G.Point R) :
    Point.extend (still D y) (r.second k) = base R k := by
  rw [second,Point.extend_extend,still,(axesPair D).second,←Point.extend_extend,r.at_one]
  rfl

theorem family_origin (w : G.Point K) : Point.extend (inputs D 1 1) (r.family w) = w := by
  rw [family,map_mul,map_mul,map_inv,first_at,r.second_at,r.at_one,one_mul,inv_one,mul_one]

theorem family_still (w : G.Point K) (y : G.Point R) :
    Point.extend (still D y) (r.family w) = y * base R w * y⁻¹ := by
  rw [family,map_mul,map_mul,map_inv,first_still,r.second_still]

theorem family_at (w y : G.Point K) (t : TorusPoints K F.rank) :
    Point.extend (inputs D y (entries D t)) (r.family w) =
      y * (F.T.τ t * w * (F.T.τ t)⁻¹) * y⁻¹ := by
  rw [family,map_mul,map_mul,map_inv,first_at,r.second_at,r.rule]

theorem on [IsAlgClosed K] (g : Geometry d) {w : G.Point K} (hw : Power p w) :
    On p (r.family w) := by
  apply (on_iff _ _).mpr
  intro a ha
  apply stage_separates g D
  intro y s
  obtain ⟨t,rfl⟩ := all_entries D s
  change (Point.extend (inputs D y (entries D t)) (r.family w)).eval a = 0
  rw [r.family_at]
  exact ha K _ ((hw.conjugate _).conjugate _)

end Rotation

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
