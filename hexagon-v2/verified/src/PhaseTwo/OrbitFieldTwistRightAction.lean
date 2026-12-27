import PhaseTwo.OrbitFieldTwistRightBase

/-! # Left regular and right-invariant coactions under a change of field and group presentation -/

namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
open Algebra.TensorProduct Orbit
open OrbitFieldChain Scalar
variable {E D : Type} [Field E] [Algebra K E] [CommRing D] [Algebra E D]
    {H : AffineGroup E D} (e : H.Isomorphism (G.extendField E))
    {I : Ideal A} {J : Ideal D}


theorem regular_change (a : A) :
    H.leftRegular.ρ (rightScalar e a) =
      liftRight D e.hom.pull ((rightScalar_extends e).coactionMap A (G.leftRegular.ρ a)) := by
  let R := D ⊗[E] D
  let : Algebra K R := Algebra.compHom R (algebraMap K E)
  let : IsScalarTower K E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let x : H.Point R := ⟨includeLeft⟩
  let g : H.Point R := ⟨includeRight⟩
  let r := rightPoints e R
  have eq : H.leftRegular.ρ (rightScalar e a) = G.leftRegular.point (r x).eval (r g) a := by
    rw [← H.leftRegular.point_universal]
    change H.leftRegular.point x.eval g (rightScalar e a) = _
    rw [H.leftRegular_point,G.leftRegular_point]
    change (r (g⁻¹*x)).eval a = _
    rw [map_mul,map_inv]
  rw [eq,point_def]
  generalize G.leftRegular.ρ a = t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | tmul a b =>
    rw [productMap_apply_tmul,Extends.coactionMap_tmul,liftRight,Algebra.TensorProduct.map_tmul]
    change (rightScalar e a ⊗ₜ[E] (1 : D)) * ((1:D) ⊗ₜ[E] rightScalar e b) =
      rightScalar e a ⊗ₜ[E] rightScalar e b
    rw [tmul_mul_tmul,mul_one,one_mul]

theorem translation_change (h : I.map (rightScalar e) = J) (a : right G I) :
    (translation H J).ρ (rightBase e h a) =
      liftRight (right H J) e.hom.pull
        ((rightBase_extends e h).coactionMap A ((translation G I).ρ a)) := by
  apply tensorMap_inj D (right H J).val Subtype.val_injective
  rw [tensorMap,← AlgebraAction.equivariant_iff.mp (translation_inclusion H J)]
  change H.leftRegular.ρ (rightScalar e ((right G I).val a)) = _
  rw [regular_change,AlgebraAction.equivariant_iff.mp (translation_inclusion G I) a]
  generalize (translation G I).ρ a = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul,Extends.coactionMap_tmul,
      Extends.coactionMap_tmul,liftRight,liftRight,Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.map_tmul]
    rfl

end
end PhaseTwo.OrbitField
