import PhaseTwo.ManuscriptPicardBruhatPatch

/-!
# The unique flag through a representative of a dense geometric unipotent class
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 35000
namespace Bruhat

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {η θ : F.Y} {x y n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {i : d.roots}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] {p : ℕ}
    [Fact p.Prime] [CharP K p] [IsDomain (Coord p G)]

theorem regular_conjugate (hs : SmoothConnected G) (g : Geometry d) (c : OppositeCharts d)
    (hx : Power p x) (hd : Incidence.Dense p x) :
    ∃ k : G.Point K, Regular c (k*x*k⁻¹) := by
  obtain ⟨a,⟨y,hy,hne⟩,ho⟩ := dense_open hx hd
  obtain ⟨v,hv⟩ := (CrossSection.unipotent_iff p hs g y).mp hy
  have he (z : G.Point K) : z.eval ((conjugate v⁻¹).pull a) = (v*z*v⁻¹).eval a := by
    rw [←Hom.point_eval,conjugate_at,inv_inv]
  obtain ⟨u,hu,hn⟩ := regular_patch g c hv (f := (conjugate v⁻¹).pull a)
    (by rw [he]; simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hne)
  rw [he] at hn
  obtain ⟨k,hk⟩ := ho _ ((CrossSection.Flags.rising_power p hu.1).conjugate v) hn
  refine ⟨v⁻¹*k,?_⟩
  have heq : v⁻¹*k*x*(v⁻¹*k)⁻¹ = u := by
    rw [mul_inv_rev,inv_inv,←mul_assoc, mul_assoc v⁻¹ k, mul_assoc v⁻¹ (k*x),←hk]
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  rwa [heq]

omit [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] [Fact p.Prime] [CharP K p]
    [IsDomain (Coord p G)] in
theorem dense_conjugate (hd : Incidence.Dense p x) (k : G.Point K) :
    Incidence.Dense p (k*x*k⁻¹) := by
  intro Z hZ h
  apply hd Z hZ
  intro g
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left] using h (g*k⁻¹)

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
