import PhaseTwo.ConeScale

/-! # The null-vector description and extension of scalar lines -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.Extension.Rigidity
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

abbrev atNull (x : Null G) := coneEval x.val x.property

theorem atNull_vector (x : Null G) : (G.conePoints (atNull x)).val = x.val.val.lin :=
  coneEval_vector x.val x.property

def nullPoints (G : AffineGroup K A) : Null G ≃ (G.Cone →ₐ[K] K) where
  toFun := atNull
  invFun := lieOfConePoint
  left_inv x := Subtype.ext (Subtype.ext (Dual.ext fun a =>
    DFunLike.congr_fun (atNull_vector x) a))
  right_inv p := coneEval_lieOfConePoint p

theorem scale_null (x : Null G) (t : K) :
    scalePoint (atNull x) t = atNull (scale x t) := by
  apply G.conePoints.injective
  apply Subtype.ext
  exact (scalePoint_vector (atNull x) t).trans
    ((congrArg (fun v => t • v) (atNull_vector x)).trans (atNull_vector (scale x t)).symm)

variable (red : G.Reductive)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]

def extendNull (x : Null G) : Null (G.extendField L) :=
  letI := (Geometric.reductions (R := L) red).1
  (nullPoints _).symm (FieldTest.lift (G.scalarCone_extends L red.smooth)
    ((Algebra.ofId K L).comp (atNull x)))

theorem extendNull_apply (x : Null G) (b : G.Cone) :
    atNull (extendNull red L x) (G.scalarCone L red.smooth b) =
      algebraMap K L (atNull x b) := by
  let := (Geometric.reductions (R := L) red).1
  change nullPoints _ ((nullPoints _).symm _) _ = _
  rw [Equiv.apply_symm_apply,FieldTest.lift_apply]
  rfl

theorem extendNull_vector (x : Null G) (a : A) :
    (extendNull red L x).val.val.lin ((1 : L) ⊗ₜ[K] a) =
      algebraMap K L (x.val.val.lin a) := by
  let := (Geometric.reductions (R := L) red).1
  rw [← atNull_vector,← atNull_vector]
  have he : (G.scalarCone_extends L red.smooth).point (atNull (extendNull red L x)) =
      (Algebra.ofId K L).comp (atNull x) := AlgHom.ext (extendNull_apply red L x)
  have h := G.scalarCone_vector L red.smooth (atNull (extendNull red L x)) a
  rw [he] at h
  exact h

variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]
variable [IsReduced R]

theorem scale_base (q : (G.extendField L).Cone →ₐ[L] R) (t : R)
    [IsReduced (L ⊗[K] G.Cone)] :
    (G.scalarCone_extends L red.smooth).point (scalePoint q t) =
      scalePoint ((G.scalarCone_extends L red.smooth).point q) t := by
  apply G.conePoints.injective
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  change G.vector (((G.scalarCone_extends L red.smooth).point (scalePoint q t)).comp
    G.polyD.restrict) a = G.vector ((scalePoint _ _).comp G.polyD.restrict) a
  rw [← G.scalarCone_vector,scalePoint_vector,scalePoint_vector,LinearMap.smul_apply,
    LinearMap.smul_apply,G.scalarCone_vector]

end
end PhaseTwo.LineField
