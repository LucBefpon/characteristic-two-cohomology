import PhaseTwo.NormalFieldRho

/-! # Reflecting the action laws through a field extension -/
namespace PhaseTwo.NormalField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K L A C W : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing C] [Algebra K C] [CommRing W] [Algebra L W]
    {g : C →+* W} (hc : Scalar.Extends K L g)
variable {Z : (G.extendField L).AlgebraAction W}
variable {ρ : C →ₐ[K] C ⊗[K] A} (hρ : ∀ x, Z.ρ (g x) = hc.coactionMap A (ρ x))
variable {R : Type} [CommRing R] [Algebra K R]

include hρ in
theorem point_rho [Algebra L R] [IsScalarTower K L R] (p : W →ₐ[L] R)
    (t : (G.extendField L).Point R) :
    hc.point (Z.point p t) = actValue ρ (hc.point p) (G.restrictPoint L R t) := by
  apply AlgHom.ext
  intro x
  rw [Scalar.Extends.point_apply,Z.point_def,hρ,actValue,AlgHom.comp_apply]
  generalize ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul c a =>
    rw [hc.coactionMap_tmul,Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul,hc.point_apply,G.restrictPoint_eval]

include hρ in
theorem lift_rho [Algebra L R] [IsScalarTower K L R] (p : C →ₐ[K] R) (t : G.Point R) :
    FieldTest.lift hc (actValue ρ p t) =
      Z.point (FieldTest.lift hc p) ((G.restrictPoint L R).symm t) := by
  apply FieldTest.point_injective hc
  have e (q : C →ₐ[K] R) : hc.point (FieldTest.lift hc q) = q :=
    (FieldTest.points hc).symm_apply_apply q
  rw [point_rho hc hρ,e,e,MulEquiv.apply_symm_apply]

theorem act_value_extend {S : Type} [CommRing S] [Algebra K S] (u : R →ₐ[K] S)
    (p : C →ₐ[K] R) (t : G.Point R) :
    u.comp (actValue ρ p t) = actValue ρ (u.comp p) (Point.extend u t) :=
  AlgHom.ext fun _ => product_apply p t.eval u _

include hρ in
def action_of_rho : G.AlgebraAction C where
  ρ := ρ
  one := by
    intro R _ _ p
    let u := Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)
    suffices e : u.comp (actValue ρ p (1 : G.Point R)) = u.comp p from
      AlgHom.ext fun x => (Scalar.Extends.original K L R).injective (DFunLike.congr_fun e x)
    apply (FieldTest.points hc).injective
    change FieldTest.lift hc _ = FieldTest.lift hc _
    rw [act_value_extend,lift_rho hc hρ,map_one,map_one,Z.point_one]
  mul := by
    intro R _ _ p t v
    let u := Algebra.TensorProduct.includeRight (R := K) (A := L) (B := R)
    suffices e : u.comp (actValue ρ p (t*v)) = u.comp (actValue ρ (actValue ρ p t) v) from
      AlgHom.ext fun x => (Scalar.Extends.original K L R).injective (DFunLike.congr_fun e x)
    apply (FieldTest.points hc).injective
    change FieldTest.lift hc _ = FieldTest.lift hc _
    rw [act_value_extend,act_value_extend,act_value_extend,lift_rho hc hρ,lift_rho hc hρ,
      lift_rho hc hρ,map_mul,map_mul,Z.point_mul]

end
end PhaseTwo.NormalField
