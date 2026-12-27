import PhaseTwo.ManuscriptPicardBruhat
import PhaseTwo.ManuscriptSteinbergFlagCell

/-!
# A torus normalizer in the big cell belongs to the upper half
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

variable [IsAlgClosed K]

theorem big (hn : F.Implements n⁻¹ w.toLinearMap)
    (hx : x ∈ F.T.half η) (hy : y ∈ F.T.half (-η)) (he : n = x*y) :
    n ∈ F.T.half η := by
  obtain ⟨s,hs,u,hu,rfl⟩ := F.T.half_mem.mp hy
  rw [←mul_assoc] at he
  let p := x*s
  have hp : p ∈ F.T.half η := (F.T.half η).mul_mem hx (F.T.torus_half _ hs)
  have h : F.LineFixed η u := by
    intro z
    let t := cocharacter η z
    let r := F.T.τ t
    have hr : r ∈ F.T.τ.range := ⟨t,rfl⟩
    have ht : u*r*u⁻¹ ∈ F.T.τ.range := by
      rw [← F.T.half_intersection η]
      constructor
      · obtain ⟨v,hv,_⟩ := hn t
        rw [inv_inv] at hv
        have hm : n*r*n⁻¹ ∈ F.T.half η := F.T.torus_half _ ⟨v,hv.symm⟩
        rw [he,mul_inv_rev,mul_assoc (x*s) u r,←mul_assoc,mul_assoc (x*s) (u*r)] at hm
        exact ((F.T.half _).mul_mem_cancel_left hp).mp
          (((F.T.half _).mul_mem_cancel_right ((F.T.half _).inv_mem hp)).mp hm)
      · have hm := F.T.rising_half _ hu
        exact (F.T.half _).mul_mem ((F.T.half _).mul_mem hm (F.T.torus_half _ hr))
          ((F.T.half _).inv_mem hm)
    obtain ⟨v,hv⟩ := ht
    have hl := ((to_limit hu).mul (LineFixed.torus _ t).limit).mul (to_limit hu).inv
    rw [inv_one,one_mul,mul_one] at hl
    have hf : F.LineFixed (- -η) (u*r*u⁻¹) := by rw [←hv];exact LineFixed.torus _ _
    have hcomm : u*r*u⁻¹ = r := hl.constant hf.limit
    change r*u*r⁻¹ = u
    calc
      _ = (u*r*u⁻¹)*u*r⁻¹ := by rw [hcomm]
      _ = u := by rw [inv_mul_cancel_right,mul_inv_cancel_right]
  rw [he,(to_limit hu).constant (by rw [neg_neg]; exact h.limit),mul_one]
  exact hp

end Bruhat

end PhaseTwo.ManuscriptPicard.Unipotent
