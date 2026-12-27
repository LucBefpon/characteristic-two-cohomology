import PhaseTwo.ResidualCocharProduct

/-!
# The norm and the difference on unit coordinates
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

variable {m t : ℕ} {R U : Type} [CommRing R] [CommRing U]
    {hs : Function.Surjective π} {hρ : Function.Surjective ρ}
namespace CocharacterForm

variable (c : CocharacterForm F w π ρ)

theorem split_embed (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    pushUnits R (torusDual π) ((c.splitUnits R).symm (a,b)) =
      pushUnits R c.I a * pushUnits R c.B b := by
  rw [splitUnits_symm,map_mul,I,B,pushUnits_comp,pushUnits_comp]

theorem first_units (a : Fin (a_w w) → Rˣ) :
    pushUnits R c.A a * (pushUnits R (torusDual w.toLinearMap) (pushUnits R c.A a))⁻¹ =
      pushUnits R c.I a := by
  rw [← pushUnits_comp,← pushUnits_sub]
  exact congrArg (fun f => pushUnits R f a) (LinearMap.ext c.first)

theorem twice_units (a : Fin (a_w w) → Rˣ) :
    (pushUnits R c.A a)^2 = pushUnits R (torusDual ρ) (pushUnits R c.P a) * pushUnits R c.I a := by
  rw [sq,← pushUnits_add,← pushUnits_comp,← pushUnits_add]
  exact congrArg (fun f => pushUnits R f a) (LinearMap.ext c.twice)

theorem fixed_units (p : Plus F w n hρ) (x : Fin r → Rˣ) :
    pushUnits R (torusDual w.toLinearMap) (pushUnits R (torusDual ρ) x) =
      pushUnits R (torusDual ρ) x := by
  rw [← pushUnits_comp]
  exact congrArg (fun f => pushUnits R f x) (LinearMap.ext p.dual_fixed)

theorem anti_units (h : Anti F w n hs) (hw : Function.Involutive w) (y : Fin s → Rˣ) :
    pushUnits R (torusDual w.toLinearMap) (pushUnits R (torusDual π) y) =
      (pushUnits R (torusDual π) y)⁻¹ := by
  rw [← pushUnits_comp,← pushUnits_neg]
  exact congrArg (fun f => pushUnits R f y) (LinearMap.ext (h.dual_neg hw))

theorem b_units (h : Anti F w n hs) (hw : Function.Involutive w) (b : Fin (s-a_w w) → Rˣ) :
    pushUnits R (torusDual w.toLinearMap) (pushUnits R c.B b) =
      (pushUnits R c.B b)⁻¹ := by
  rw [B,pushUnits_comp,anti_units h hw]

theorem difference_units (h : Anti F w n hs) (p : Plus F w n hρ)
    (x : Fin r → Rˣ) (a : Fin (a_w w) → Rˣ) (b : Fin (s-a_w w) → Rˣ) :
    (pushUnits R (torusDual w.toLinearMap) (c.equivUnits R (x,a,b)))⁻¹ *
      c.equivUnits R (x,a,b) = pushUnits R (torusDual π) ((c.splitUnits R).symm (a,b^2)) := by
  rw [equivUnits_apply,map_mul,map_mul,fixed_units p,c.b_units h p.involutive,
    split_embed,← first_units,map_pow]
  group
  rw [zpow_two]
  ac_rfl

end CocharacterForm

end
end PhaseTwo.Residual

