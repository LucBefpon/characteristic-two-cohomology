import PhaseTwo.OrbitFieldStarCovariance

/-! The geometric highest-vector restriction test transforms with the defining ideal. -/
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
    [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2] [Algebra.FiniteType K A]
    (red : G.Reductive)
variable [CharP K 2] (σ : L ≃ₐ[K] L)
open SquarePair

theorem eval_bar (x : G.H) : onCone red (G.barExt x) = G.evalH x :=
  congrArg Subtype.val (red.extEvaluation_bar x)

omit [IsAlgClosed L] in
theorem eval_scalar (x : G.H) :
    (G.extendField L).evalH (G.scalarBarH L x) = G.scalarCone L red.smooth (G.evalH x) := by
  rw [← eval_bar red,SquarePair.cone_field red,G.scalarExt_bar,eval_bar (red.extendField L)]

omit [IsAlgClosed L] [CharP L 2] [CharP K 2] in
theorem coefficient_map {B C D R : Type} [CommRing B] [CommRing C] [CommRing D] [CommRing R]
    [Algebra K B] [Algebra L C] [Algebra K D] [Algebra L R]
    {i : B →+* C} {j : D →+* R} (v : Scalar.Extends K L i) (w : Scalar.Extends K L j)
    (f : B →ₐ[K] D) (q : C →ₐ[L] R) (h : ∀ b, q (i b) = j (f b)) (x : C) :
    q (coefficient v σ x) = coefficient w σ (q x) := by
  obtain ⟨s,hs⟩ := v.expand x
  rw [← hs]
  simp only [map_sum,coefficient_smul,coefficient_ground,map_smul,h]

omit [IsAlgClosed L] in
theorem coefficient_eval (x : (G.extendField L).H) :
    (G.extendField L).evalH (coefficient (G.scalarBarH_extends L) σ x) =
      coefficient (coneModel red L) σ ((G.extendField L).evalH x) :=
  coefficient_map σ (G.scalarBarH_extends L) (coneModel red L) G.evalH (G.extendField L).evalH
    (eval_scalar red) x

variable {x y : Null (G.extendField L)}

theorem translate_cup (h : translate (coneModel red L) σ (coneIdeal x) = coneIdeal y)
    (v : (G.extendField L).H) :
    cupL (red.extendField L) y (coefficient (G.scalarBarH_extends L) σ v) = 0 ↔
      cupL (red.extendField L) x v = 0 := by
  rw [cupL_zero,cupL_zero,← coneIdeal_mem,← coneIdeal_mem,coefficient_eval red,← h,translate_mem]

theorem translated_action (h : translate (coneModel red L) σ (coneIdeal x) = coneIdeal y)
    (g : (G.extendField L).Point L) (v : (G.extendField L).H)
    (hv : cupL (red.extendField L) x v ≠ 0) :
    cupL (red.extendField L) y ((G.extendField L).cupAction.rep.onPoints g⁻¹
      (coefficient (G.scalarBarH_extends L) σ v)) ≠ 0 := by
  rw [AlgebraAction.act_rep,cupL_equiv]
  intro hg
  apply hv
  rw [← translate_cup red σ h]
  have e := congrArg ((firstAction (lieAct (red.extendField L) y)
    (red.extendField L).smooth).act g) hg
  rwa [← AlgHom.comp_apply, ← AlgebraAction.act_mul,mul_inv_cancel,AlgebraAction.act_one,map_zero] at e

end
end PhaseTwo.OrbitFieldStar
