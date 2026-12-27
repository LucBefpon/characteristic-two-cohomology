import PhaseTwo.ManuscriptEarlySpecialByTrace

/-! # Vanishing of off-diagonal entries above a normal unipotent subgroup -/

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

variable {K}
theorem diagonal {U : Subgroup ((quotientGroup K h).Point K)}
    (hn : U.Normal) (hu : (quotientGroup K h).Unipotent U) {g : (group K n).Point K}
    (hg : (projection K h).point g ∈ U) (i j : I n) (hij : i ≠ j) :
    points K n K g i j = 0 := by
  let x := points K n K g
  have e (c : K) : Special.tr (x ^ 2) + (c * x i j) ^ 2 = 0 ↔
      Special.tr (1 : Mat n K) = 0 := by
    let a := (points K n K).symm (transvec hij.symm c)
    have hm : (projection K h).point (g * (a * g * a⁻¹)) ∈ U := by
      rw [map_mul,map_mul,map_mul,map_inv]
      exact U.mul_mem hg (hn.conj_mem _ hg _)
    have ht := trace_vanish h (hu _ hm)
    have ha : points K n K a = transvec hij.symm c := (points K n K).apply_symm_apply _
    rw [map_mul,map_mul,map_mul,map_inv,ha,trace_conj] at ht
    exact ht
  have hx : Special.tr (x^2) = Special.tr x ^ 2 := by
    rw [Special.tr,pow_two x,Matrix.SpecialLinearGroup.coe_mul,
      ManuscriptLate.Special.trace_square K,pow_two]
    rfl
  by_contra hz
  have hz' : x i j ≠ 0 := hz
  have he : Special.tr (1 : Mat n K) = 0 := (e (Special.tr x / x i j)).mp (by
    rw [div_mul_cancel₀ _ hz',hx,CharTwo.add_self_eq_zero])
  have h1 := (e 1).mpr he
  have h0 := (e 0).mpr he
  rw [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at h0
  rw [h0,zero_add,one_mul] at h1
  exact hz' (eq_zero_of_pow_eq_zero h1)

end ByScalars

end
end PhaseTwo.Manuscript.Special
