import PhaseTwo.GroundSectionCoordinates
import PhaseTwo.GroundMatrixValue
import PhaseTwo.GroundCostandard

/-! # Regular section coordinates defined over the ground field -/
namespace PhaseTwo.GroundSection
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}
    {L S : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    [CommRing S] [Algebra L S] {F : (G.extendField L).Flag} {d : F.Data}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}
namespace Normalization
variable {p : Model d X Y e} (N : Normalization p)

def entry (i : d.Λ) : R →ₗ[K] Relative.Twist K A := matrix X (N.coordinate i)

theorem entry_intertwines (i : d.Λ) :
    X.rep.Intertwines G.frobeniusTwist.leftRegular.rep (N.entry i) :=
  matrix_intertwines _ _

theorem entry_value (i : d.Λ) (x : R) (g : (G.extendField L).Point L) :
    evaluate G L (N.entry i x) g * N.scale i = value p i g (e x) := by
  rw [evaluate_apply,entry,
    matrix_value X (N.coordinate i) p.geo.scalar p.geo.coaction
      (value p i 1) (N.scale i) (N.coord i),← map_inv,p.geo.points,value_point]

theorem entry_mem (i : d.Λ) (x : R) : N.entry i x ∈ induced d i.val := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (N.scale i)⁻¹ (by decide : 0 < 2)
  refine (induced_iff _ _).mpr ⟨a • (p.E (e x)).val.coeff i,
    Submodule.smul_mem _ _ ((p.E (e x)).property i),fun g => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,mul_pow,ha,← value_apply,← N.entry_value,
    mul_comm _ (N.scale i),← mul_assoc,inv_mul_cancel₀ (N.nonzero i),one_mul]

variable [Algebra.FiniteType K A] (s : G.Smooth)

include s in
theorem entry_zero_iff (i : d.Λ) (x : R) :
    N.entry i x = 0 ↔ (p.E (e x)).val.coeff i = 0 := by
  constructor
  · intro h
    funext g
    apply (sq_eq_zero_iff).mp
    rw [← value_apply,← N.entry_value,h,map_zero,Pi.zero_apply,zero_mul]
  intro h
  apply evaluate_injective (L := L) s
  rw [map_zero]
  funext g
  apply mul_right_cancel₀ (N.nonzero i)
  rw [N.entry_value,value_apply,h,Pi.zero_apply,zero_mul,zero_pow (by decide : 2 ≠ 0)]

end Normalization
end
end PhaseTwo.GroundSection
