import PhaseTwo.CartanCommutant
import PhaseTwo.CartanStarGeometric

/-! # Diagonal operators remain diagonal after arbitrary extension of the splitting field -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open WeightBlock HeightField GaloisProjection
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {L : Type} [Field L] [Algebra K L]

def sliced (T : Module.End L (L ⊗[K] R)) (u : L →ₗ[K] K) : Module.End K R :=
  (CharTwo.slice u).comp ((T.restrictScalars K).comp Algebra.TensorProduct.includeRight.toLinearMap)

theorem sliced_apply (T : Module.End L (L ⊗[K] R)) (u : L →ₗ[K] K) (x : R) :
    sliced T u x = CharTwo.slice u (T ((1:L) ⊗ₜ[K] x)) := rfl

variable (X : G.AlgebraAction R) (T : Module.End L (L ⊗[K] R))

theorem sliced_rational (hT : (action L X).rep.Intertwines (action L X).rep T)
    (u : L →ₗ[K] K) : X.rep.Intertwines X.rep (sliced T u) := by
  have hu (v : G.Dual) (x : R) :
      (action L X).rep.action (upperDual L v) ((1:L) ⊗ₜ[K] x) =
        (1:L) ⊗ₜ[K] X.rep.action v x :=
    upper_action (Scalar.Extends.original K L R) (action_scalar L X) v x
  have hc (v : G.Dual) (z : L ⊗[K] R) :
      X.rep.action v (CharTwo.slice u z) =
        CharTwo.slice u ((action L X).rep.action (upperDual L v) z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul c x =>
      rw [slice_tmul,map_smul,← Scalar.smul_one,map_smul,hu,Scalar.smul_one,slice_tmul]
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro v x
  rw [sliced_apply,hc,(Bar.FiniteGroup.intertwines_all _ _ _).mp hT,hu,sliced_apply]

theorem lift_diagonal (p : Module.End K R) {x : R} (hp : p x = x) (hn : x ≠ 0)
    (hs : ∀ u, ∃ c : K, p.comp (sliced T u) = c • p) :
    ∃ c : L, ∀ z, p.baseChange L (T z) = c • p.baseChange L z := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hn
  let c := value f (p.baseChange L (T ((1:L) ⊗ₜ[K] x)))
  have row (u : L →ₗ[K] K) (y : R) :
      CharTwo.slice u (p.baseChange L (T ((1:L) ⊗ₜ[K] y))) = u c • p y := by
    obtain ⟨b,hb⟩ := hs u
    have he (r : R) : CharTwo.slice u (p.baseChange L (T ((1:L) ⊗ₜ[K] r))) = b • p r :=
      (CharTwo.slice_natural u p _).symm.trans (LinearMap.congr_fun hb r)
    have hc : u c = b := by
      unfold c
      rw [← value_cross,he,hp,map_smul,hf,smul_eq_mul,mul_one]
    rw [he,hc]
  have one (y : R) : p.baseChange L (T ((1:L) ⊗ₜ[K] y)) =
      c • p.baseChange L ((1:L) ⊗ₜ[K] y) := by
    apply CharTwo.slice_ext
    intro u
    rw [row,LinearMap.baseChange_tmul,Scalar.smul_one,slice_tmul]
  refine ⟨c,fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb,smul_add]
  | tmul a y => rw [← Scalar.smul_one,map_smul,map_smul,one,map_smul,smul_comm]

end
end PhaseTwo.CartanStar
