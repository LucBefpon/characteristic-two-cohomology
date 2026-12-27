import PhaseTwo.CartanStarCoherence

/-! # Absolute Galois action on the geometric projectors and weight labels -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Algebra.TensorProduct GaloisAction
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP E 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

omit [CharP E 2] in
def basedLabel (d : F.Data) (σ : L ≃ₐ[K] L) (i : d.Λ) : d.Λ :=
  ⟨based red F σ i.val,(based_lambda red d σ i.val).mpr i.property⟩

omit [CharP E 2] in
theorem basedLabel_one (d : F.Data) (i : d.Λ) : basedLabel red d 1 i = i :=
  Subtype.ext (based_one red F _)

omit [CharP E 2] in
theorem basedLabel_mul (d : F.Data) (σ τ : L ≃ₐ[K] L) (i : d.Λ) :
    basedLabel red d (σ * τ) i = basedLabel red d σ (basedLabel red d τ i) :=
  Subtype.ext (based_mul red F σ τ _)

variable [Normal K E]

theorem absolute_move (σ : L ≃ₐ[K] L) (i : d.Λ) :
    basedLabel red d σ i = (u.system red hs).move (σ.restrictNormal E) i :=
  Subtype.ext (based_restrict u red hs σ i)

include hs in
theorem absolute_projection (σ : L ≃ₐ[K] L) (i : d.Λ) (x : L ⊗[K] R) :
    geometricProjection u (basedLabel red d σ i) (permute σ x) =
      permute σ (geometricProjection u i x) := by
  let τ := σ.restrictNormal E
  let j := (u.system red hs).move τ i
  have h (b : E) : σ (algebraMap E L b) = algebraMap E L (τ b) :=
    (σ.restrictNormal_commutes E b).symm
  have hz (z : L ⊗[E] (E ⊗[K] R)) :
      (WeightBlock.project u.iso j).baseChange L (lift E σ z) =
        lift E σ ((WeightBlock.project u.iso i).baseChange L z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a x =>
      rw [lift_tmul h,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,lift_tmul h]
      exact congrArg (fun y => σ a ⊗ₜ[E] y) ((u.system red hs).move_pr τ i x)
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  rw [absolute_move u red hs,← cancel_lift,geometric_apply,geometric_apply,← cancel_lift]
  exact congrArg (cancelBaseChange K E L L R) (hz x)

include hs in
theorem absolute_conjugate (σ : L ≃ₐ[K] L) (i : d.Λ) :
    GaloisAction.conjugate σ (geometricProjection u i) =
      geometricProjection u (basedLabel red d σ i) := by
  rw [conjugate_eq_iff]
  exact fun x => (absolute_projection u red hs σ i x).symm

end
end PhaseTwo.CartanStar
