import PhaseTwo.ManuscriptEarlySpecialMiddleRing
import CharTwo.VertexSchemeTorusPoints

/-! # The scalar subgroup scheme in the standard torus -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable (K) [Infinite K] [Algebra K R] [Algebra K S]

def scale (n : ℕ) (u : Rˣ) : (group K n).Point R :=
  (Hull.incl (torus K n).τ.range).point ((torus K n).pointOfUnits fun _ => u)

omit [Infinite K] [Algebra K R] in
theorem value_const (u : Rˣ) (h : u ^ (n+1) = 1) (i : I n) :
    value (fun _ => u) i = u := by
  cases i using Fin.lastCases with
  | cast => rw [value_cast]
  | last =>
    rw [value_last,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact inv_eq_of_mul_eq_one_right (by rwa [← pow_succ])

theorem scale_letter (u : Rˣ) (h : u ^ (n+1) = 1) (i : I n) :
    ((torus K n).pointOfUnits fun _ => u).eval ((torus K n).characterCoord (letter i)) = (u : R) := by
  rw [Torus.pointOfUnits_eval]
  congr 1
  cases i using Fin.lastCases with
  | last =>
    simp only [letter,Fin.lastCases_last,zpow_neg,zpow_one,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,inv_pow]
    exact inv_eq_of_mul_eq_one_right (by rwa [← pow_succ])
  | cast i =>
    rw [letter,Fin.lastCases_castSucc]
    exact Torus.chartIndex_eval (fun _ => u) i

theorem scale_first (u : Rˣ) (h : u ^ (n+1) = 1) {r : ℕ} (hr : r ≤ n+1) :
    ((torus K n).pointOfUnits fun _ => u).eval ((torus K n).characterCoord (first n r)) =
      (u : R)^r := by
  have e : (torus K n).characterCoord (first n r) =
      ∏ i ∈ initial n r, (torus K n).characterCoord (letter i) := by
    apply Torus.coord_ext
    intro t
    rw [Torus.chartPoint_eval,first,char_sum,Units.coe_prod,map_prod]
    exact Finset.prod_congr rfl fun _ _ => (Torus.chartPoint_eval _ _ _).symm
  rw [e,map_prod]
  simp only [scale_letter K u h,Finset.prod_const,initial_card hr]

omit [Infinite K] in
theorem entry_π (i j : I n) :
    Hull.π (torus K n).τ.range (entry K n i j) =
      if i = j then (torus K n).characterCoord (letter i) else 0 := by
  apply Torus.coord_ext
  intro t
  rw [apply_ite ((torus K n).chartPoint t).eval,Torus.chartPoint_eval,map_zero]
  exact torus_entry K n t i j

theorem scale_entry (u : Rˣ) (h : u ^ (n+1) = 1) (i j : I n) :
    points K n R (scale K n u) i j = if i = j then (u : R) else 0 := by
  change ((torus K n).pointOfUnits fun _ => u).eval (Hull.π (torus K n).τ.range (entry K n i j)) = _
  rw [entry_π,apply_ite ((torus K n).pointOfUnits fun _ => u).eval,scale_letter K u h,map_zero]

theorem scale_central (u : Rˣ) (h : u ^ (n+1) = 1) (g : (group K n).Point R) :
    scale K n u * g = g * scale K n u := by
  apply (points K n R).injective
  rw [map_mul,map_mul]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change ∑ k, points K n R (scale K n u) i k * points K n R g k j =
    ∑ k, points K n R g i k * points K n R (scale K n u) k j
  simp only [scale_entry K u h,ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact mul_comm _ _

end
end PhaseTwo.Manuscript.Special
