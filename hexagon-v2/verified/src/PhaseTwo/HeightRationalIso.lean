import PhaseTwo.HeightAction
import CharTwo.RationalUntwist

/-! # Rationality of the specified tensor comparison -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {X : G.AlgebraAction R} {S : Type} [CommRing S]

theorem trans [Algebra K S] {D : Type} [CommRing D] [Algebra K D]
    {Y : G.AlgebraAction S} {Z : G.AlgebraAction D} {e : R ≃ₐ[K] S} {j : S ≃ₐ[K] D}
    (h : RationalIso X Y e) (k : RationalIso Y Z j) :
    RationalIso X Z (e.trans j) := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_action.mpr
  intro u x
  exact (AlgebraAction.Equivariant.on_rep k.forward u (e x)).trans (congrArg j (AlgebraAction.Equivariant.on_rep h.forward u x))

variable {L : Type} [Field L] [Algebra K L] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
  {Y : (G.extendField L).AlgebraAction S} (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))

include he in
theorem rational_base : RationalIso (action L X) Y h.equiv := by
  apply rationalIso_of_equivariant
  apply AlgebraAction.equivariant_iff.mpr
  intro z
  change Y.ρ (h.equiv z) = Algebra.TensorProduct.map _ _ (rho L X z)
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,map_smul,h.equiv_one,he,rho_one]
    rfl

end
end PhaseTwo.CohomologyHeight
