import CharTwo.VertexStageEvaluate
import CharTwo.VertexStageContra
import CharTwo.SymbolAdjunctionCoefficient

/-!
# The contragredient action on arbitrary test algebras

Evaluation of the rational dual is the actual dual of the inverse
operator on the extended module, including over nonreduced rings.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K A M S : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]

def pairing (t : S ⊗[K] Module.Dual K M) : S ⊗[K] M →ₗ[S] S :=
  LinearMap.liftBaseChange S (extend S t)

theorem pairing_add (t u : S ⊗[K] Module.Dual K M) :
    pairing (t+u) = pairing t + pairing u := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  simp only [pairing,LinearMap.add_apply,LinearMap.liftBaseChange_tmul,map_add]

theorem pairing_right (t : S ⊗[K] Module.Dual K M) (s : S) (x : M) :
    pairing t (s ⊗ₜ[K] x) = s • Representation.scalar S (Module.Dual.eval K M x) t := by
  rw [pairing,LinearMap.liftBaseChange_tmul]
  apply congrArg (s • ·)
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul c f => rw [extend_tmul,Representation.scalar_tmul]; rfl

theorem pairing_left (s : S) (f : Module.Dual K M) (x : S ⊗[K] M) :
    pairing (s ⊗ₜ[K] f) x = s • Representation.scalar S f x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb,smul_add]
  | tmul c x =>
    rw [pairing,LinearMap.liftBaseChange_tmul,extend_tmul,Representation.scalar_tmul,
      Algebra.smul_def (f x),Algebra.smul_def (f x),smul_eq_mul,smul_eq_mul]
    ac_rfl

variable [Module.Finite K M] (hd : G.separating) (V : G.Representation M)

theorem contra_coeff (f : Module.Dual K M) (x : M) :
    (contra hd V).coeff (Module.Dual.eval K M x) f = G.σ (V.coeff f x) := by
  apply hd
  intro g
  rw [←Point.inv_eval]
  exact ((contra hd V).coeff_eval (Module.Dual.eval K M x) (G.pointDual g) f).trans
    ((contra_point hd V g f x).trans (V.coeff_eval f (G.pointDual g⁻¹) x).symm)

theorem contra_test (g : G.Point S) (t : S ⊗[K] Module.Dual K M) (z : S ⊗[K] M) :
    pairing ((contra hd V).onTest S g t) z = pairing t (V.onTest S g⁻¹ z) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,pairing_add,LinearMap.add_apply,ha,hb]
  | tmul s f =>
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul c x =>
      rw [pairing_right,pairing_left,
        show s ⊗ₜ[K] f = s • ((1 : S) ⊗ₜ[K] f) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        show c ⊗ₜ[K] x = c • ((1 : S) ⊗ₜ[K] x) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        map_smul,map_smul,map_smul,map_smul,←Representation.coeff_test,←Representation.coeff_test,
        contra_coeff,←Point.inv_eval,smul_comm]

end
end CharTwo.Canonical.Stage
