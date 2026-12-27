import PhaseTwo.GroundSectionPresentation

/-! # Weight and matrix coefficients for rational endomorphisms over any field -/
namespace PhaseTwo.HeightCommutant
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {X : G.AlgebraAction R}
    {n : ℕ} {σ : (splitTorus K n).Hom G} {T : R →ₗ[K] R}

theorem preserves_weight (hT : X.rep.Intertwines X.rep T)
    {b : Lattice n} {x : R} (hx : UpperField.Weight σ X b x) :
    UpperField.Weight σ X b (T x) := by
  have he : (X.alongHom σ).rep.Intertwines (X.alongHom σ).rep T := by
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u y
    rw [X.alongHom_action,X.alongHom_action]
    exact (Bar.FiniteGroup.intertwines_all _ _ _).mp hT _ _
  change (X.alongHom σ).rep.coact x = x ⊗ₜ[K] AddMonoidAlgebra.single b (1:K) at hx
  change (X.alongHom σ).rep.coact (T x) = T x ⊗ₜ[K] AddMonoidAlgebra.single b (1:K)
  rw [he,hx,TensorProduct.map_tmul,LinearMap.id_apply]

theorem matrix_scalar (hT : X.rep.Intertwines X.rep T)
    (φ : R →ₗ[K] K) {c : K} (hc : ∀ x, φ (T x) = c * φ x) (x : R) :
    GroundSection.matrix X φ (T x) = c • GroundSection.matrix X φ x := by
  change G.σ.toLinearMap (CharTwo.slice φ (X.rep.coact (T x))) =
    c • G.σ.toLinearMap (CharTwo.slice φ (X.rep.coact x))
  rw [← map_smul, hT]
  apply congrArg
  generalize X.rep.coact x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,smul_add]
  | tmul y a =>
    rw [TensorProduct.map_tmul,LinearMap.id_apply,slice_tmul,slice_tmul,hc,mul_smul]

end
end PhaseTwo.HeightCommutant
