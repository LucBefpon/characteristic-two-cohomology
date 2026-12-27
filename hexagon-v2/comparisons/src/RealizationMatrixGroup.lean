import RealizationCoordinates
import CharTwo.LocalDifferentialCharacter

/-! # The reduced affine matrix group and the action of distributions -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.MatrixHull
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] [Module.Finite L M]
  (U : Subgroup (Module.End L M)ˣ)

def delta : Coord U →ₐ[L] Coord U ⊗[L] Coord U where
  toFun a := (has_delta U a).choose
  map_zero' := (tests U |>.prod (tests U)) (fun ⟨x,y⟩ => by
    dsimp only
    rw [(has_delta U _).choose_spec,map_zero,map_zero])
  map_one' := (tests U |>.prod (tests U)) (fun ⟨x,y⟩ => by
    dsimp only
    rw [(has_delta U _).choose_spec,map_one,map_one])
  map_add' a b := (tests U |>.prod (tests U)) (fun ⟨x,y⟩ => by
    dsimp only
    rw [(has_delta U _).choose_spec,map_add,map_add,(has_delta U _).choose_spec,
      (has_delta U _).choose_spec])
  map_mul' a b := (tests U |>.prod (tests U)) (fun ⟨x,y⟩ => by
    dsimp only
    rw [(has_delta U _).choose_spec,map_mul,map_mul,(has_delta U _).choose_spec,
      (has_delta U _).choose_spec])
  commutes' c := (tests U |>.prod (tests U)) (fun ⟨x,y⟩ => by
    dsimp only
    rw [(has_delta U _).choose_spec,AlgHom.commutes,AlgHom.commutes])

theorem delta_eval (x y : U) (a : Coord U) :
    productMap (ev U x) (ev U y) (delta U a) = ev U (x*y) a := (has_delta U a).choose_spec x y

def group : AffineGroup L (Coord U) :=
  Hopf.scheme (ev U) (delta U) (inverse U) (tests U) (delta_eval U) (fun _ _ => rfl)

def point : U →* (group U).Point L :=
  Hopf.points (ev U) (delta U) (inverse U) (tests U) (delta_eval U) (fun _ _ => rfl)

theorem point_eval (u : U) (a : Coord U) : (point U u).eval a = a.val u := rfl

theorem separating : (group U).separating := fun _ _ h => tests U (fun u => h (point U u))

def mat : (group U).Dual →ₗ[L] Module.End L M :=
  (Module.evalEquiv L (Module.End L M)).symm.toLinearMap.comp
    ((entry U true).dualMap.comp (Dual.equiv (group U)).toLinearMap)

theorem mat_apply (u : (group U).Dual) (f : Module.Dual L (Module.End L M)) :
    f (mat U u) = u.lin (entry U true f) :=
  LinearMap.congr_fun ((Module.evalEquiv L (Module.End L M)).apply_symm_apply
    (u.lin.comp (entry U true))) f

theorem mat_point (u : U) : mat U ((group U).pointDual (point U u)) = u.val.val := by
  apply Representation.dual_ext (K := L)
  intro f
  rw [mat_apply]
  rfl

theorem mat_one : mat U 1 = 1 := by
  have h := mat_point U 1
  rw [map_one,map_one] at h
  exact h

theorem mat_mul (u v : (group U).Dual) : mat U (u*v) = mat U u * mat U v := by
  let b := Module.finBasis L (Module.End L M)
  apply Representation.dual_ext (K := L)
  intro f
  let l i := f.comp (LinearMap.mulLeft L (b i))
  have he (X Y : Module.End L M) : ∑ i, b.coord i X * l i Y = f (X*Y) := by
    conv_rhs => rw [← b.sum_repr X,Finset.sum_mul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc,map_smul];rfl
  have h : (group U).Δ (entry U true f) =
      ∑ i, entry U true (b.coord i) ⊗ₜ[L] entry U true (l i) := by
    apply (tests U).prod (tests U)
    rintro ⟨x,y⟩
    change productMap (ev U x) (ev U y) (delta U _) =
      productMap (ev U x) (ev U y) _
    rw [delta_eval,map_sum]
    simp only [productMap_apply_tmul]
    exact (he x.val.val y.val.val).symm
  rw [mat_apply,Dual.mul_apply,h,map_sum,← he]
  exact Finset.sum_congr rfl fun i _ => by rw [pair_tmul,mat_apply,mat_apply]

def onPoints : (group U).Point L →* (Module.End L M)ˣ where
  toFun g :=
    ⟨mat U ((group U).pointDual g),mat U ((group U).pointDual g⁻¹),
      by rw [← mat_mul,← map_mul,mul_inv_cancel,map_one,mat_one],
      by rw [← mat_mul,← map_mul,inv_mul_cancel,map_one,mat_one]⟩
  map_one' := Units.ext (by
    change mat U ((group U).pointDual 1) = 1
    rw [map_one,mat_one])
  map_mul' x y := Units.ext (by
    change mat U ((group U).pointDual (x*y)) = _
    rw [map_mul,mat_mul];rfl)

theorem on_point (u : U) : onPoints U (point U u) = u.val := Units.ext (mat_point U u)

def tangent : (group U).lie →ₗ[L] Module.End L M := (mat U).comp (group U).lie.subtype

theorem tangent_apply (v : (group U).lie) (f : Module.Dual L (Module.End L M)) :
    f (tangent U v) = v.val.lin (entry U true f) := mat_apply U _ _

theorem entry_eval (g : (group U).Point L) (f : Module.Dual L (Module.End L M)) :
    g.eval (entry U true f) = f (onPoints U g).val := (mat_apply U ((group U).pointDual g) f).symm

theorem entry_inv (g : (group U).Point L) (f : Module.Dual L (Module.End L M)) :
    g.eval (entry U false f) = f (onPoints U g)⁻¹.val := by
  rw [← map_inv,← entry_eval,Point.inv_eval]
  rfl

#print axioms group
#print axioms mat_mul
#print axioms onPoints
end PhaseTwo.Manuscript.Forms.Construction.MatrixHull
