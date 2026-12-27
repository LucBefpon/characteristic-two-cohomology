import PhaseTwo.ResidualCocharForm
import CharTwo.LocalSeparation

/-!
# Integral duality and reduction modulo two
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice _root_.PhaseTwo.Rep CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K A : Type} [Field K]
    [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K}
    {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r}
 
open Module

open scoped Matrix

def torusDual (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) :
    CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice r where
  toFun := dualMap f
  map_add' x y := funext fun _ => pair_add _ x y
  map_smul' k x := funext fun _ => local_pair_scale _ x k

theorem torusDual_apply (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) (y : CharTwo.Lattice s) :
    torusDual f y = dualMap f y := rfl

theorem dual_ext {x y : CharTwo.Lattice r} (h : ∀ a, Lattice.pair a x = Lattice.pair a y) :
    x = y := by
  funext i
  have he (a : CharTwo.Lattice r) : Lattice.pair (unitVector i) a = a i := by
    rw [← pair_unit a i]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  exact (he x).symm.trans ((h _).trans (he y))

theorem dual_injective {f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s}
    (hf : Function.Surjective f) : Function.Injective (torusDual f) := by
  intro a b he
  apply dual_ext
  intro x
  obtain ⟨y,rfl⟩ := hf x
  change dualMap f a = dualMap f b at he
  rw [← dual_pair,← dual_pair,he]

theorem dual_image {f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s}
    (hf : Function.Surjective f) (x : CharTwo.Lattice r) :
    x ∈ LinearMap.range (torusDual f) ↔ ∀ a, f a = 0 → Lattice.pair a x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ a ha
    rw [torusDual_apply,dual_pair,ha,zero_pair]
  intro h
  obtain ⟨k,hk⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨dualMap k x,dual_ext ?_⟩
  intro a
  rw [torusDual_apply,dual_pair,dual_pair]
  have he : f (k (f a)) = f a := LinearMap.congr_fun hk _
  exact sub_eq_zero.mp ((sub_pair _ _ _).symm.trans (h (k (f a) - a) (by rw [map_sub,he,sub_self])))

theorem dual_inverse (v : CharTwo.Lattice r ≃ₗ[ℤ] CharTwo.Lattice s) (x : CharTwo.Lattice r) :
    dualMap v.toLinearMap (dualMap v.symm.toLinearMap x) = x := by
  apply dual_ext
  intro a
  rw [dual_pair,dual_pair,LinearEquiv.coe_coe,LinearEquiv.coe_coe,v.symm_apply_apply]

def dualW (w : F.P ≃ₗ[ℤ] F.P) : F.P ≃ₗ[ℤ] F.P where
  toLinearMap := torusDual w.toLinearMap
  invFun := dualMap w.symm.toLinearMap
  left_inv := dual_inverse w.symm
  right_inv := dual_inverse w

theorem dualW_apply (w : F.P ≃ₗ[ℤ] F.P) (x : F.Y) : dualW (F := F) w x = dualMap w.toLinearMap x :=
  rfl

theorem dualW_involutive (hw : Function.Involutive w) : Function.Involutive (dualW (F := F) w) := by
  intro x
  apply dual_ext
  intro a
  rw [dualW_apply,dualW_apply,dual_pair,dual_pair,LinearEquiv.coe_coe,hw a]

theorem dualW_diff (w : F.P ≃ₗ[ℤ] F.P) : diffMatrix (dualW (F := F) w) = (diffMatrix w)ᵀ := by
  ext i j
  change unitVector j i - Lattice.pair (w (unitVector i)) (unitVector j) =
    unitVector i j - w (unitVector i) j
  rw [pair_unit]
  simp only [unitVector,Pi.single_apply,eq_comm]

theorem dualW_rank (w : F.P ≃ₗ[ℤ] F.P) : a_w (dualW (F := F) w) = a_w w := by
  unfold a_w diffMod2 diffOnField
  rw [dualW_diff]
  exact Matrix.rank_transpose ((diffMatrix w).map (Int.castRingHom (ZMod 2)))

end
end PhaseTwo.Residual

