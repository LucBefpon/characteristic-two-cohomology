import PhaseTwo.OrbitFieldLinearSpan

/-! # Both vertex differentials into the Lie algebra over K -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)
open CharTwo.AffineGroup.OrbitRank

/-- Evaluate derivatives on the linear functions on the Lie algebra. -/
def lieDifferential :
    tangentSpace (c.origin) →ₗ[K] G.lie where
  toFun v := ⟨Dual.ofLin G (v.val.comp ((lieRestrict I).toLinearMap.comp G.linearJet)),
    fun a b => by
      change v.val (lieRestrict I (G.linearJet (a*b))) =
        G.ε a * v.val (lieRestrict I (G.linearJet b)) +
        G.ε b * v.val (lieRestrict I (G.linearJet a))
      rw [G.linearJet_product,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
        smul_eq_mul,smul_eq_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lieDifferential_apply
    (v : tangentSpace (c.origin)) (f : Module.Dual K G.lie) :
    f (lieDifferential c v) = v.val (lieRestrict I (G.model.linear f)) := by
  obtain ⟨a,rfl⟩ := G.jetCovector_surjective f
  rfl

theorem lieDifferential_inj :
    Function.Injective (lieDifferential c) := by
  intro v w h
  have he : ∀ a, v.val (lieRestrict I (G.linearJet a)) =
      w.val (lieRestrict I (G.linearJet a)) :=
    fun a => congrArg (fun u : G.lie => u.val.lin a) h
  have hx (i : G.Index) : v.val (lieRestrict I (MvPolynomial.X i)) =
      w.val (lieRestrict I (MvPolynomial.X i)) := by
    rw [← G.linearJet_coordLift,he]
  have h1 {R : Type} [CommRing R] [Algebra K R] {p : R →ₐ[K] K}
      (v : tangentSpace p) : v.val 1 = 0 := by
    have hv := v.property 1 1
    rw [map_one,mul_one,one_mul] at hv
    exact (left_eq_add.mp hv)
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  obtain ⟨p,rfl⟩ := lie_onto I a
  induction p using MvPolynomial.induction_on with
  | C c =>
    change v.val (lieRestrict I (algebraMap K G.Q c)) =
      w.val (lieRestrict I (algebraMap K G.Q c))
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul,map_smul,h1,h1]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,v.property,w.property,hx,hp]

def groupDifferential :
    tangentSpace (g.identity) →ₗ[K] G.lie where
  toFun v := ⟨Dual.ofLin G (v.val.comp (groupRestrict J).toLinearMap), fun a b => by
    change v.val (groupRestrict J (a*b)) =
      G.ε a * v.val (groupRestrict J b) + G.ε b * v.val (groupRestrict J a)
    rw [map_mul,v.property,g.identity_apply,g.identity_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem groupDifferential_inj :
    Function.Injective (groupDifferential g) := by
  intro v w he
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := group_onto J b
  exact congrArg (fun u : G.lie => u.val.lin a) he


theorem lie_image : LinearMap.range (lieDifferential c) = linearSpan I := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩ p hp
    rw [lieDifferential_apply,hp,map_zero]
  intro v hv
  obtain ⟨w,hw⟩ := (show KernelField.vector L v ∈
      LinearMap.range (Span.lieDifferential (red.extendField L) x) by
    rw [Span.lie_image]
    exact (c.span_iff v).mp hv)
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  obtain ⟨d,hd⟩ := descend_tangent c.presentation.scalar_quotient c.origin_base w u
  refine ⟨d,Subtype.ext (Dual.ext fun a => ?_)⟩
  change d.val (lieRestrict I (G.linearJet a)) = v.val.lin a
  rw [hd,c.base_poly,G.scalarQ_linear]
  change u ((Span.lieDifferential (red.extendField L) x w).val.lin (Scalar.incl K L A a)) = _
  rw [hw,Scalar.incl_apply,KernelField.vector_eval,Algebra.algebraMap_eq_smul_one,map_smul,
    hu,smul_eq_mul,mul_one]

end
end PhaseTwo.OrbitField
