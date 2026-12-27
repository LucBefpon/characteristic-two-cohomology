import PhaseTwo.ABComplementGround

/-! # The same conjugator identifies all scheme points of the Levi -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep


theorem move_commutes (T : G.Torus r) (u : G.Point K) (w : G.Point R) :
    TorusCommutes (T.moved u⁻¹) w ↔ TorusCommutes T ((base R u)⁻¹ * w * base R u) := by
  constructor
  · intro h t
    have e := congrArg (conjugate u).point (h t)
    simpa only [Torus.moved_apply,conjugate_point,base_mul,base_inv,inv_inv,mul_assoc,
      inv_mul_cancel_left,inv_mul_cancel,mul_one] using e
  intro h t
  have e := congrArg (conjugate u⁻¹).point (h t)
  simpa only [Torus.moved_apply,conjugate_point,base_mul,base_inv,inv_inv,mul_assoc,
    mul_inv_cancel_left,mul_inv_cancel,mul_one] using e

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
  {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}

theorem Transport.points (h : Transport T η (ι.point (R := K)).range u)
    (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion) (w : G.Point R) :
    w ∈ ι.point.range ↔ GroundFixed T η ((base R u)⁻¹ * w * base R u) := by
  obtain ⟨s,D,hD⟩ := ground_torus T η
  let E := D.moved u⁻¹
  have hE : (ι.point (R := K)).range =
      Subgroup.centralizer (E.τ.range : Set (G.Point K)) := by
    apply Subgroup.ext
    intro x
    rw [h.2,← ground_iff,← hD,← show TorusCommutes E x ↔
      TorusCommutes D (u⁻¹*x*u) from move_commutes D u x,Subgroup.mem_centralizer_iff]
    constructor
    · rintro e _ ⟨t,rfl⟩
      exact (e t).symm
    exact fun e t => (e _ ⟨t,rfl⟩).symm
  have he : (ι.point (R := K)).range = E.central ⊤ := by
    apply le_antisymm
    · rw [Torus.central_top]
      exact subset_neutral hE.le (ι.image_connected (redL.connected K)) (Subgroup.one_mem _)
    rw [hE]
    exact E.central_commutes _
  rw [centralizer_iff redL red hc he,← hD]
  exact move_commutes D u w

end
end PhaseTwo.ABComplement
