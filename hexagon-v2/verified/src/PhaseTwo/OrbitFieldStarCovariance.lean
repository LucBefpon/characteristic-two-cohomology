import PhaseTwo.OrbitFieldLabels
import PhaseTwo.CartanStarLaw

/-! Transport of scalar-extended representations under field automorphisms. -/
namespace PhaseTwo.OrbitFieldStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Highest CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open OrbitField OrbitFieldLabels Orbit
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] (σ : L ≃ₐ[K] L)
variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}

theorem slice (g : (G.extendField L).Point L) (z : B ⊗[K] A) :
    Bar.FiniteGroup.slice ((HeightConjugate.action G σ).points g).eval.toLinearMap
      (h.coactionMap A z) =
    coefficient h σ (Bar.FiniteGroup.slice g.eval.toLinearMap (h.coactionMap A z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b a =>
    rw [h.coactionMap_tmul,Bar.FiniteGroup.slice_simple,Bar.FiniteGroup.slice_simple,
      coefficient_smul,coefficient_ground]
    exact congrArg (fun c : L => c • j b) (Geometric.transfer_eval σ.toAlgHom g a)

theorem on_points (hy : ∀ x, Y.ρ (j x) = h.coactionMap A (X.ρ x))
    (g : (G.extendField L).Point L) (x : C) :
    Y.rep.onPoints ((HeightConjugate.action G σ).points g) (coefficient h σ x) =
      coefficient h σ (Y.rep.onPoints g x) := by
  have e (b : B) :
      Y.rep.onPoints ((HeightConjugate.action G σ).points g) (j b) =
      coefficient h σ (Y.rep.onPoints g (j b)) := by
    change Bar.FiniteGroup.slice _ (Y.ρ (j b)) =
      coefficient h σ (Bar.FiniteGroup.slice _ (Y.ρ (j b)))
    rw [hy]
    exact slice σ h g (X.ρ b)
  obtain ⟨s,hs⟩ := h.expand x
  rw [← hs]
  simp only [map_sum,coefficient_smul,coefficient_ground,map_smul,e]

end
end PhaseTwo.OrbitFieldStar
