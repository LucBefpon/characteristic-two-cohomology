import PhaseTwo.ResidualCocharBasis

/-!
# Cocharacter matrices on test points

The map on units is covariant in the integral cocharacter lattice and
natural in the test algebra, including nonreduced algebras.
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

def pushUnits (R : Type) [CommRing R] (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) :
    (Fin r → Rˣ) →* (Fin s → Rˣ) where
  toFun x j := ∏ i, x i ^ f (unitVector i) j
  map_one' := by funext j; simp
  map_mul' x y := by funext j; simp only [Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]

theorem pushUnits_apply (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) (x : Fin r → Rˣ)
    (j : Fin s) : pushUnits R f x j = ∏ i, x i ^ f (unitVector i) j := rfl

theorem pushUnits_natural (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s)
    (p : R →+* U) (x : Fin r → Rˣ) :
    (fun i => Units.map p.toMonoidHom (pushUnits R f x i)) =
      pushUnits U f (fun i => Units.map p.toMonoidHom (x i)) := by
  funext j
  rw [pushUnits_apply,pushUnits_apply,map_prod]
  exact Finset.prod_congr rfl (fun _ _ => map_zpow _ _ _)

theorem pushUnits_dual (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s)
    (x : TorusPoints K s) : pushUnits K (torusDual f) x = pullPoints K f x := by
  funext j
  rw [pushUnits_apply]
  change (∏ i, x i ^ Lattice.pair (f (unitVector j)) (unitVector i)) =
    ∏ i, x i ^ f (unitVector j) i
  exact Finset.prod_congr rfl (fun i _ => by rw [pair_unit])

theorem pushUnits_id (x : Fin r → Rˣ) : pushUnits R LinearMap.id x = x := by
  funext j
  rw [pushUnits_apply,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [LinearMap.id_apply,unitVector,Pi.single_eq_same,zpow_one]
  intro i _ hi
  rw [LinearMap.id_apply,unitVector,Pi.single_eq_of_ne (Ne.symm hi),zpow_zero]

theorem pushUnits_zero (x : Fin r → Rˣ) :
    pushUnits R (0 : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) x = 1 := by
  funext j
  simp [pushUnits_apply]

theorem pushUnits_add (f g : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) (x : Fin r → Rˣ) :
    pushUnits R (f+g) x = pushUnits R f x * pushUnits R g x := by
  funext j
  simp only [pushUnits_apply,LinearMap.add_apply,Pi.add_apply,zpow_add,Pi.mul_apply,
    Finset.prod_mul_distrib]

theorem pushUnits_neg (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) (x : Fin r → Rˣ) :
    pushUnits R (-f) x = (pushUnits R f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pushUnits_add,neg_add_cancel,pushUnits_zero]

theorem pushUnits_sub (f g : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) (x : Fin r → Rˣ) :
    pushUnits R (f-g) x = pushUnits R f x * (pushUnits R g x)⁻¹ := by
  rw [sub_eq_add_neg,pushUnits_add,pushUnits_neg]

theorem zpow_total (u : Rˣ) (a : Fin s → ℤ) : (∏ i, u ^ a i) = u ^ (∑ i, a i) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty,zpow_zero]
  | insert i S hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]

theorem pushUnits_comp (g : CharTwo.Lattice s →ₗ[ℤ] CharTwo.Lattice t)
    (f : CharTwo.Lattice r →ₗ[ℤ] CharTwo.Lattice s) (x : Fin r → Rˣ) :
    pushUnits R (g.comp f) x = pushUnits R g (pushUnits R f x) := by
  funext j
  simp only [pushUnits_apply,LinearMap.comp_apply,← Finset.prod_zpow,← zpow_mul]
  rw [Finset.prod_comm (s := Finset.univ (α := Fin s))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [zpow_total]
  apply congrArg (x i ^ ·)
  have he := congrArg (fun y => g y j) (sum_unit (f (unitVector i)))
  simpa only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] using he.symm

end
end PhaseTwo.Residual

