import PhaseTwo.ManuscriptEarlySpecialScalarQuotient

/-! # Coordinate functions on the quotient by the scalar subgroup -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open PhaseTwo.Chart PhaseTwo.Residual PhaseTwo.Span CharTwo.Symbol.Jets
open CharTwo.Geometric CharTwo.Stabilizer CharTwo.Vertex
variable {K} {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {π : (group K n).Hom G} {p : ℕ} {y : Null (group K n)}

open scoped TensorProduct
namespace ByScalars
variable (K) (h : p ∣ n+1) [Algebra K R]

def fixed (n p : ℕ) : Subalgebra K (Coord K n) where
  carrier := {a | ∀ (D : Type) [CommRing D] [Algebra K D] (g : (group K n).Point D)
    (u : Dˣ), u ^ p = 1 → (g * scale K n u).eval a = g.eval a}
  algebraMap_mem' _ _ _ _ _ _ _ := by rw [AlgHom.commutes,AlgHom.commutes]
  zero_mem' _ _ _ _ _ _ := by rw [map_zero,map_zero]
  one_mem' _ _ _ _ _ _ := by rw [map_one,map_one]
  add_mem' {x y} hx hy D _ _ g u hu := by rw [map_add,map_add,hx D g u hu,hy D g u hu]
  mul_mem' {x y} hx hy D _ _ g u hu := by rw [map_mul,map_mul,hx D g u hu,hy D g u hu]

omit [NeZero n] [CharP K 2] in
theorem scale_inverse (u : Rˣ) (hu : u^(n+1) = 1) : (scale K n u)⁻¹ = scale K n u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply (points K n R).injective
  rw [map_mul,map_one]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [mul_apply]
  have hi : u⁻¹ ^ (n+1) = 1 := by rw [inv_pow,hu,inv_one]
  rw [Finset.sum_eq_single i]
  · rw [scale_entry K u hu,scale_entry K u⁻¹ hi,ite_eq_left rfl,mul_ite,Units.mul_inv,mul_zero]
    exact Matrix.one_apply.symm
  · intro k _ hk
    rw [scale_entry K u hu,ite_eq_right hk.symm,zero_mul]
  · exact fun hn => absurd (Finset.mem_univ _) hn

omit [NeZero n] [CharP K 2] in
theorem scale_action (g : (group K n).Point R) (u : Rˣ) (hu : u^(n+1) = 1) (i j : I n) :
    (g * scale K n u).eval (entry K n i j) = g.eval (entry K n i j) * ↑u := by
  rw [← points_entry,map_mul,mul_apply]
  simp only [scale_entry K u hu,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

omit [NeZero n] [CharP K 2] in
include h in
theorem inv {x : Coord K n} (hx : x ∈ fixed K n p) : (group K n).σ x ∈ fixed K n p := by
  intro D _ _ g u hu
  rw [← Point.inv_eval,← Point.inv_eval,mul_inv_rev,scale_inverse K u (powered h hu),
    scale_central K u⁻¹ (by rw [inv_pow,powered h hu,inv_one])]
  exact hx D g⁻¹ u⁻¹ (by rw [inv_pow,hu,inv_one])

omit [NeZero n] [CharP K 2] in
include h in
theorem power (i j : I n) : (entry K n i j)^p ∈ fixed K n p := by
  intro D _ _ g u hu
  rw [map_pow,map_pow,scale_action K g u (powered h hu),mul_pow,
    ← Units.val_pow_eq_pow_val,hu,Units.val_one,mul_one]

omit [NeZero n] [CharP K 2] in
include h in
theorem pair (i j r s : I n) :
    entry K n i j * (group K n).σ (entry K n r s) ∈ fixed K n p := by
  intro D _ _ g u hu
  rw [map_mul,map_mul,scale_action K g u (powered h hu),← Point.inv_eval,← Point.inv_eval,
    mul_inv_rev,scale_inverse K u (powered h hu),scale_central K u⁻¹ (by rw [inv_pow,powered h hu,inv_one]),
    scale_action K g⁻¹ u⁻¹ (by rw [inv_pow,powered h hu,inv_one]),mul_mul_mul_comm,Units.mul_inv,mul_one]

end ByScalars

end
end PhaseTwo.Manuscript.Special
