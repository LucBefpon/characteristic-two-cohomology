import PhaseTwo.ManuscriptPicardSectionRadical

/-!
# The flag of a rescaled conjugate

At a conjugating point k for the original section, the translated flag
is represented by k times the family variable times the rotated inverse
of k. The extra torus factor on the right belongs to the standard Borel.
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

namespace Rotation
variable (r : Rotation D)

def mark (k : G.Point K) : G.Point (Stage D) :=
  base (Stage D) k * first D * r.second k⁻¹

theorem mark_at (k y : G.Point K) (t : TorusPoints K F.rank) :
    Point.extend (inputs D y (entries D t)) (r.mark k) =
      k*y*(F.T.τ t*k⁻¹*(F.T.τ t)⁻¹) := by
  rw [mark,map_mul,map_mul,extend_base,first_at,second_at,r.rule]
  rfl

theorem mark_still (k : G.Point K) (y : G.Point R) :
    Point.extend (still D y) (r.mark k) = base R k * y * (base R k)⁻¹ := by
  rw [mark,map_mul,map_mul,extend_base,first_still,second_still,base_inv]

theorem marked [IsAlgClosed K] [Algebra.FiniteType K A]
    (hs : Incidence.Standard j (Hull.incl (F.T.half d.twiceRho)) (k*w*k⁻¹))
    (a : Stage D →ₐ[K] K) (b : C →ₐ[K] K)
    (he : Point.extend a (r.family w) = Point.extend b (radicalPoint j k)) :
    Point.extend a (r.mark k) ∈ F.T.half d.twiceRho := by
  obtain ⟨y,s,rfl⟩ := inputs_surjective D a
  obtain ⟨t,rfl⟩ := all_entries D s
  let u : N.Point K := ⟨b⟩
  change _ = Point.extend u.eval (radicalPoint j k) at he
  rw [r.family_at,radical_ground] at he
  let h := k*y*F.T.τ t*k⁻¹
  have hh : Incidence.Admits j (k*w*k⁻¹) h⁻¹ := by
    refine ⟨u,?_⟩
    rw [inv_inv]
    have ht := congrArg (fun z => k*z*k⁻¹) he.symm
    simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] at ht
    rw [ht]
    unfold h
    group
  have ht := (Hull.rational _ (F.T.half_closed d.twiceRho)).le (hs _ hh)
  have hm : h ∈ F.T.half d.twiceRho := by
    simpa only [inv_inv] using (F.T.half _).inv_mem ht
  rw [r.mark_at,←mul_assoc,←mul_assoc]
  exact (F.T.half _).mul_mem hm ((F.T.half _).inv_mem (F.T.torus_half _ ⟨t,rfl⟩))

end Rotation

end SectionOrbit

end PhaseTwo.ManuscriptPicard.Unipotent
