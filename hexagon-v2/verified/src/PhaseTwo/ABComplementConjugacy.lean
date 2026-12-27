import PhaseTwo.ABComplementStep

/-! # Odd-order lifts through a solvable 2-group are conjugate -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement

variable {P : Type} [Group P] {U : Subgroup P} {x y : P} {n : ℕ}

def layer (U : Subgroup P) (j : ℕ) := (Subgroup.derivedSeries U j).map U.subtype

theorem layer_zero (U : Subgroup P) : layer U 0 = U := by
  rw [layer, Subgroup.derivedSeries_zero, Subgroup.map_top, U.range_subtype]

theorem layer_succ (U : Subgroup P) (j : ℕ) :
    layer U (j+1) = ⁅layer U j, layer U j⁆ := by
  rw [layer, Subgroup.derivedSeries_succ, Subgroup.map_commutator]
  rfl

theorem layer_le (U : Subgroup P) (j : ℕ) : layer U j ≤ U := by
  rintro _ ⟨a, _, rfl⟩
  exact a.property

theorem preserves_layer (h : Preserves y U) (j : ℕ) : Preserves y (layer U j) := by
  induction j with
  | zero => rwa [layer_zero]
  | succ j ih => rw [layer_succ]; exact ih.commutator

/-- No finiteness assumption on U. Each element of U may have its own
2-power exponent. The conjugator is produced by descent down the derived series. -/
theorem conjugacy [Group.IsSolvable U] (hy : Preserves y U) (ha : x*y⁻¹ ∈ U)
    (hn : Odd n) (hxn : x^n = 1) (hyn : y^n = 1)
    (hp : ∀ v ∈ U, ∃ k : ℕ, v^(2^k : ℕ) = 1) :
    ∃ u ∈ U, u⁻¹*x*u = y := by
  have h (j : ℕ) : ∃ u ∈ U, u⁻¹*x*u*y⁻¹ ∈ layer U j := by
    induction j with
    | zero => exact ⟨1, U.one_mem, by rw [inv_one, one_mul, mul_one, layer_zero]; exact ha⟩
    | succ j ih =>
      obtain ⟨u, hu, he⟩ := ih
      have hpow : (u⁻¹*x*u)^n = 1 := by
        have ht := congrArg (MulAut.conj u⁻¹) hxn
        rw [map_pow, map_one] at ht
        simpa only [MulAut.conj_apply, inv_inv] using ht
      obtain ⟨v, hv, ht⟩ := step (preserves_layer hy j) he hn hpow hyn
        (fun w hw => hp w (layer_le _ _ hw))
      refine ⟨u*v, U.mul_mem hu (layer_le _ _ hv), ?_⟩
      rw [layer_succ]
      convert ht using 1
      group
  obtain ⟨j,hj⟩ := Group.IsSolvable.solvable (G := U)
  obtain ⟨u,hu,hxy⟩ := h j
  rw [layer, hj, Subgroup.map_bot, Subgroup.mem_bot, mul_inv_eq_one] at hxy
  exact ⟨u, hu, hxy⟩

end
end PhaseTwo.ABComplement
