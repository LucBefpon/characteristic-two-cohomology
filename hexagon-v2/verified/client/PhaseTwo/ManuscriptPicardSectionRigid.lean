import PhaseTwo.ManuscriptPicardSectionDual

/-!
# Rigidity of the geometric Springer fibre at the regular representative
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

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Fact p.Prime] [CharP K p]
    {χ : Fin F.rank → A}

theorem Rotation.rigid (r : Rotation D) (g : Geometry d) (hr : d.RootRank)
    (hw : Power p (D.cells z)) (he : ∀ i, restrict p G (χ i) = 0)
    (hf : Depth.FullRank χ (D.cells z).eval) (hj : Upper p j)
    (hs : Incidence.Standard j (Hull.incl (F.T.half d.twiceRho)) (k*D.cells z*k⁻¹)) :
    Incidence.Rigid j (Hull.incl (F.T.half d.twiceRho)) (k*D.cells z*k⁻¹) := by
  intro y hy h
  obtain ⟨u,hu⟩ := h
  let v := (base (Trunc K 2) k)⁻¹ * y⁻¹ * base (Trunc K 2) k
  have hv : Point.extend (DualTest.origin K K) v = 1 := by
    rw [show v = _ from rfl,map_mul,map_mul,map_inv,map_inv,extend_base,hy,inv_one,
      mul_one,inv_mul_cancel]
  have hh : Point.extend (still D v) (r.family (D.cells z)) =
      Point.extend u.eval (radicalPoint j k) := by
    rw [r.family_still,radical_at,hu,base_constant,base_mul,base_mul,base_inv]
    unfold v
    group
  have hm := r.marked_dual g hr hw he hf hj hs _ _ (still_origin D v _ hv) hh
  have hmark : Point.extend (still D v) (r.mark k) = y⁻¹ := by
    rw [r.mark_still]
    unfold v
    group
  rw [hmark] at hm
  simpa only [inv_inv] using ((Hull.incl (F.T.half d.twiceRho)).point (R := Trunc K 2)).range.inv_mem hm

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
