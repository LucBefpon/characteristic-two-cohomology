import PhaseTwo.HeightTwist
import PhaseTwo.FrobeniusActionComparison

/-! # The intrinsic height of a relative Frobenius factor over an algebraically closed field -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

open Relative
variable [CharP K 2] [Algebra.FiniteType K A]
variable {U : G.frobeniusTwist.AlgebraAction R}
  (hu : X.Over U G.relativeFrobenius (AlgHom.id K R))

include hu in
theorem factors (s : G.Smooth) : Representation.FactorsFrobenius X.rep :=
  (X.frobenius_factor_iff s).mpr ⟨U,hu,fun _ hv => FrobeniusAction.factor_unique s hv hu⟩

variable [IsAlgClosed K]

omit [Algebra.FiniteType K A] in
theorem drop_tensor (G : AffineGroup K A) (z : Untwist K R ⊗[K] A) :
    (drop_extends K R).coactionMap A z =
      (Untwist.of K _).symm (G.untwistTensor R z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]; rfl
  | tmul r a =>
    rw [Scalar.Extends.coactionMap_tmul,untwistTensor_tmul,RingEquiv.symm_apply_apply]
    rfl

include hu

theorem drop_coaction (s : G.Smooth) (x : Untwist K R) :
    (show (G.extendField (Scalars K)).AlgebraAction (Target K R) from U).ρ
        (dropTwist K R x) =
      (drop_extends K R).coactionMap A ((X.untwist s (factors hu s)).ρ x) := by
  obtain ⟨a,rfl⟩ := (Untwist.of K R).surjective x
  rw [drop_tensor G,X.untwist_coaction s (factors hu s) hu,RingEquiv.symm_apply_apply]
  rfl

theorem twist_closed (red : G.Reductive) :
    height (twist_red red) U = half (height red X) := by
  let : CharP (Scalars K) 2 := inferInstanceAs (CharP K 2)
  obtain ⟨F⟩ := flag_existence K _ red
  obtain ⟨d⟩ := F.data_exists red
  apply increasing_ext
  intro m
  apply Submodule.ext
  intro x
  have h := height_original (drop_extends K R) (drop_coaction hu red.smooth)
    red m (Untwist.of K R x)
  rw [height_closed red _ d,d.untwist_height,Untwist.mem_sub,Untwist.val_of] at h
  rw [half_space,height_closed red X d]
  exact h

end
end PhaseTwo.HeightField
