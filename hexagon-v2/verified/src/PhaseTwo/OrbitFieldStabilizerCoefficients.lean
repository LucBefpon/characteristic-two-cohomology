import PhaseTwo.OrbitFieldStabilizerDense

/-! # Matrix coefficients of the two infinitesimal stabilizer tests -/
namespace PhaseTwo.OrbitFieldStabilizer
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open HeightConjugate LineField KernelField Module
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

def overVector (R : Type) [CommRing R] [Algebra K R] (v : G.lie) : A →ₗ[K] R :=
  (Algebra.ofId K R).toLinearMap.comp v.val.lin

theorem overVector_comp {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (v : G.lie) : f.toLinearMap.comp (overVector R v) = overVector S v :=
  LinearMap.ext fun a => f.commutes (v.val.lin a)

variable [CharP K 2] [Algebra.FiniteType K A]

/-- The coefficient at a test function of the adjoint action on a constant vector. -/
def adjCoeff (v : G.lie) (a : A) : G.Involutions :=
  Inversion.restrict G.σ (G.adj G.generic⁻¹ (overVector A v) a)

/-- The coefficient at a test function of the bracket with a constant vector. -/
def bracketCoeff (v : G.lie) (a : A) : G.Cone :=
  let u := G.vector G.polyD.restrict
  G.conv u (overVector G.Cone v) a + G.conv (overVector G.Cone v) u a

variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
omit [CharP L 2] in
theorem adjCoeff_eval (y : Invol (G.extendField L)) (v : G.lie) (a : A) :
    involutionEval y.val y.property (G.scalarI L (adjCoeff v a)) =
      (localAd y.val (KernelField.vector L v)).val.lin (1 ⊗ₜ[K] a) := by
  have h (b : A) : (KernelField.vector L v).val.lin (1 ⊗ₜ[K] b) =
      overVector L v b := vector_eval L v b
  rw [adjCoeff,G.scalarI_restrict,involutionEval_restrict,Scalar.incl_apply,
    ← G.restrictPoint_eval,localAd_lin,G.restrict_adj L _ h,map_inv]
  have he := G.adj_extend G.generic⁻¹ (overVector A v) (G.restrictPoint L L y.val).eval
  rw [map_inv,G.extend_generic,overVector_comp] at he
  exact LinearMap.congr_fun he a

omit [CharP L 2] in
theorem bracketCoeff_test (f : G.Cone →ₐ[K] L) (v : G.lie) (a : A) :
    f (bracketCoeff v a) = G.conv (G.vector (f.comp G.polyD.restrict)) (overVector L v) a +
      G.conv (overVector L v) (G.vector (f.comp G.polyD.restrict)) a := by
  let u := G.vector G.polyD.restrict
  let w := overVector G.Cone v
  have h : f.toLinearMap.comp u = G.vector (f.comp G.polyD.restrict) := rfl
  rw [bracketCoeff,map_add]
  change (f.toLinearMap.comp (G.conv u w)) a + (f.toLinearMap.comp (G.conv w u)) a = _
  rw [G.conv_extend,G.conv_extend,h,show f.toLinearMap.comp w = _ from overVector_comp f v]

theorem bracketCoeff_eval (red : G.Reductive) (x : Null (G.extendField L)) (v : G.lie) (a : A) :
    atNull x (G.scalarCone L red.smooth (bracketCoeff v a)) =
      ((G.extendField L).model.ad x.val (KernelField.vector L v)).val.lin (1 ⊗ₜ[K] a) := by
  let := (Geometric.reductions (R := L) red).1
  let f := (G.scalarCone_extends L red.smooth).point (atNull x)
  have hu (b : A) : x.val.val.lin (1 ⊗ₜ[K] b) = G.vector (f.comp G.polyD.restrict) b := by
    rw [← atNull_vector]
    exact G.scalarCone_vector L red.smooth (atNull x) b
  have hv (b : A) : (KernelField.vector L v).val.lin (1 ⊗ₜ[K] b) =
      overVector L v b := vector_eval L v b
  rw [model_ad,Dual.lin_add,LinearMap.add_apply,Dual.lin_mul,Dual.lin_mul,
    G.restrict_conv L hu hv,G.restrict_conv L hv hu]
  exact bracketCoeff_test f v a

end
end PhaseTwo.OrbitFieldStabilizer
