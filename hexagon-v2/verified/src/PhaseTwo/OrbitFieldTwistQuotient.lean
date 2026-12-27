import PhaseTwo.FrobeniusActionComparison
import PhaseTwo.OrbitFieldSplitting

/-! # Rational quotient actions factor through the same Frobenius twist -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open FrobeniusAction


theorem quotient_twist [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)
    {C : Type} [CommRing C] [Algebra K C] {X : G.AlgebraAction B}
    {U : G.frobeniusTwist.AlgebraAction B} {Y : G.AlgebraAction C}
    {f : B →ₐ[K] C} (hf : Function.Surjective f) (he : X.Equivariant Y f)
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K B)) :
    ∃! V : G.frobeniusTwist.AlgebraAction C, Y.Over V G.relativeFrobenius (AlgHom.id K C) := by
  have hk (v : G.frobeniusTwist.Dual) (b : B) (hb : f b = 0) :
      f (U.rep.action v b) = 0 := by
    obtain ⟨u,rfl⟩ := G.relativeFrobenius.dual_surjective (G.relativeFrobenius_injective s) v
    rw [dual_action hx,← he.on_rep,hb,map_zero]
  obtain ⟨V,hV⟩ := AlgebraAction.exists_of_surjective U f hf hk
  have hv : Y.Over V G.relativeFrobenius (AlgHom.id K C) := by
    apply over_action.mpr
    intro u c
    obtain ⟨b,rfl⟩ := hf c
    rw [AlgHom.id_apply,he.on_rep,hV.on_rep,dual_action hx,AlgHom.id_apply]
  exact ⟨V,hv,fun _ h => factor_unique s h hv⟩

end
end PhaseTwo.OrbitField
