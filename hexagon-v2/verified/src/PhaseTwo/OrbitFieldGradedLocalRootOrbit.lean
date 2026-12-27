import PhaseTwo.OrbitFieldGradedLocalRoot
import PhaseTwo.OrbitFieldModel
import CharTwo.ScalarQuotient

/-! # Detecting rational roots on the orbit after a Galois extension -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K E L B C D : Type} [Field K] [Field E] [Algebra K E] [Field L]
    [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra E C] [CommRing D] [Algebra E D]
    {i : B →+* C} {I : Ideal B} {J : Ideal C} {H : AffineGroup E D}

theorem quotient_scalar (s : Scalar.Extends K E i) (e : I.map i = J) :
    Scalar.Extends K E (Scalar.quotient i e) := by
  subst J
  exact s.quotient_map I

theorem root_orbit [CharP K 2] [CharP L 2] [IsGalois K E]
    [IsReduced D] [IsReduced (L ⊗[E] D)] (s : Scalar.Extends K E i)
    {X : H.AlgebraAction C} {p : C →ₐ[E] E} (e : I.map i = Orbit.ideal X p)
    {a : B} {b : D} (he : X.orbitAt p (i a) = b^2)
    {z : L ⊗[K] (B ⧸ I)} (hz : z^2 = (1:L) ⊗ₜ[K] Ideal.Quotient.mk I a) :
    ∃ c : B ⧸ I, c^2 = Ideal.Quotient.mk I a := by
  let v := (OrbitField.action X p).orbitAt (Orbit.point X p)
  have hv : Function.Injective v := (OrbitField.model X p).inj
  have hd : IsReduced (C ⧸ Orbit.ideal X p) := isReduced_of_injective v hv
  exact root_split (quotient_scalar s e) v hv
    ((DFunLike.congr_fun (OrbitField.compare X p) (i a)).trans he) hz

end
end PhaseTwo.OrbitFieldGradedLocal
