import PhaseTwo.LineFieldMinimal
import PhaseTwo.SquarePairAction

/-! # Integration over perfect fields, including finite fields -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable [PerfectRing K 2]

def exp : Null G ≃ {g : G.Point K // g ^ 2 = 1} :=
  (nullPoints G).trans ((points red K).trans G.involutionPoints)

theorem exp_paired :
    Paired red (atNull x) (involutionEval (exp red x).val (exp red x).property) := by
  change Paired red (atNull x)
    (G.involutionPoints.symm (G.involutionPoints (points red K (atNull x))))
  rw [Equiv.symm_apply_apply]
  exact paired red _

theorem exp_iff (y : {g : G.Point K // g^2 = 1}) :
    exp red x = y ↔ Paired red (atNull x) (involutionEval y.val y.property) := by
  constructor
  · rintro rfl
    exact exp_paired red x
  intro h
  exact (G.involutionPoints (R := K)).symm.injective ((exp_paired red x).right h)

theorem exp_closed [IsAlgClosed K] : exp red x = expPoint red x :=
  (exp_iff red x _).mpr (exponential red x)

theorem exp_equivariant : Rep.IntegrationEquivariant (exp red) := by
  intro g v
  have h : atNull (tr v g) = (G.coneAction red.smooth).point (atNull v) g⁻¹ := by
    have he : atNull (tr v g) = (atNull v).comp ((G.coneAction red.smooth).act g⁻¹) :=
      coneEval_translate red.smooth v.val v.property g (tr v g).property rfl
    rw [he,AlgebraAction.act,AlgebraAction.point_extend,extend_base,AlgHom.comp_id]
    rfl
  have e := points_act red (atNull v) g⁻¹
  rw [← h] at e
  apply Point.ext
  change (points red K (atNull (tr v g))).comp (Inversion.restrict G.σ) = _
  rw [e,G.involution_point red.smooth,inv_inv]
  rfl

theorem exp_line {φ : (additiveLine K).Hom G} (h : Canonical red x φ) (t : K) :
    φ.point (linePoint K t) = (exp red (scale x t)).val := by
  have hp := Paired.map h (aeval t)
  rw [ray_ground] at hp
  have e := hp.right (exp_paired red (scale x t))
  exact Point.ext (AlgHom.ext fun a => DFunLike.congr_fun e (Inversion.restrict G.σ a))

theorem integrates :
    ∃! φ : (additiveLine K).Hom G,
      Canonical red x φ ∧ φ.tangent (unit K) = x.val ∧
      ∀ t : K, φ.point (linePoint K t) = (exp red (scale x t)).val := by
  obtain ⟨φ,h,_⟩ := exists_perfect red x
  exact ⟨φ,⟨h,derivative red x h,exp_line red x h⟩,fun _ k => unique red x k.1 h⟩

end
end PhaseTwo.LineField
