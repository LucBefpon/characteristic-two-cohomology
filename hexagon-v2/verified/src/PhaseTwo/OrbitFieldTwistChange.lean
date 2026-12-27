import PhaseTwo.OrbitFieldTwist
import PhaseTwo.FrobeniusActionExtension

/-! # Coactions on quotient rings commute with arbitrary base change -/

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


theorem quotient_change [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)
    {L C D E : Type} [Field L] [Algebra K L] [CharP L 2]
    [CommRing C] [Algebra K C] [CommRing D] [Algebra L D] [CommRing E] [Algebra L E]
    {i : B →+* D} {j : C →+* E} (v : Scalar.Extends K L i) (w : Scalar.Extends K L j)
    {U : G.frobeniusTwist.AlgebraAction B} {V : G.frobeniusTwist.AlgebraAction C}
    {U' : (G.extendField L).frobeniusTwist.AlgebraAction D}
    {V' : (G.extendField L).frobeniusTwist.AlgebraAction E}
    {f : B →ₐ[K] C} {g : D →ₐ[L] E}
    (hf : Function.Surjective f) (he : U.Equivariant V f) (he' : U'.Equivariant V' g)
    (comm : ∀ b, j (f b) = g (i b))
    (hc : ∀ b, U'.ρ (i b) = FrobeniusAction.change (G := G) s v (U.ρ b)) (c : C) :
    V'.ρ (j c) = FrobeniusAction.change (G := G) s w (V.ρ c) := by
  obtain ⟨b,rfl⟩ := hf c
  rw [comm,AlgebraAction.equivariant_iff.mp he',hc,AlgebraAction.equivariant_iff.mp he]
  generalize U.ρ b = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul b a =>
    rw [change_tmul,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul,
      change_tmul,comm]
    rfl

end
end PhaseTwo.OrbitField
