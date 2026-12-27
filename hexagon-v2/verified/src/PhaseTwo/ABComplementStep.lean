import PhaseTwo.ABComplementNorm

/-! # Conjugating two lifts modulo the commutator subgroup -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement

variable {P : Type} [Group P] {U : Subgroup P} {x y : P} {n : ℕ}

/-- Positive invariance suffices throughout the induction. -/
def Preserves (x : P) (U : Subgroup P) : Prop := ∀ v ∈ U, x * v * x⁻¹ ∈ U

theorem Preserves.mul (hx : Preserves x U) (hy : Preserves y U) : Preserves (x*y) U := by
  intro v hv
  convert hx _ (hy _ hv) using 1
  group

theorem Preserves.of_mem (hx : x ∈ U) : Preserves x U :=
  fun _ hv => U.mul_mem (U.mul_mem hx hv) (U.inv_mem hx)

theorem Preserves.commutator (hx : Preserves x U) : Preserves x ⁅U,U⁆ := by
  let f := (MulAut.conj x).toMonoidHom
  have hf : U.map f ≤ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact hx v hv
  have hl : (⁅U,U⁆ : Subgroup P).map f ≤ ⁅U,U⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono hf hf
  intro v hv
  exact hl (Subgroup.mem_map_of_mem f hv)

def conjMap (hx : Preserves x U) : U →* U where
  toFun a := ⟨x*a.val*x⁻¹, hx _ a.property⟩
  map_one' := Subtype.ext (by change x*1*x⁻¹ = 1; group)
  map_mul' a b := Subtype.ext (by
    change x*(a.val*b.val)*x⁻¹ = x*a.val*x⁻¹*(x*b.val*x⁻¹)
    group)

/-- The partial cocycle x^k y^(-k), valued in U. -/
def orbit (hx : Preserves x U) (ha : x*y⁻¹ ∈ U) : ℕ → U
  | 0 => 1
  | k+1 => conjMap hx (orbit hx ha k) * ⟨x*y⁻¹, ha⟩

theorem orbit_val (hx : Preserves x U) (ha : x*y⁻¹ ∈ U) (k : ℕ) :
    (orbit hx ha k).val = x^k * (y^k)⁻¹ := by
  induction k with
  | zero => rw [pow_zero, pow_zero, inv_one, mul_one]; rfl
  | succ k ih =>
    change x * (orbit hx ha k).val * x⁻¹ * (x*y⁻¹) = _
    rw [ih, pow_succ' x, pow_succ' y, mul_inv_rev]
    group

theorem step (hy : Preserves y U) (ha : x*y⁻¹ ∈ U)
    (hn : Odd n) (hxn : x^n = 1) (hyn : y^n = 1)
    (hp : ∀ v ∈ U, ∃ k : ℕ, v^(2^k : ℕ) = 1) :
    ∃ u ∈ U, u⁻¹*x*u*y⁻¹ ∈ ⁅U,U⁆ := by
  have hx : Preserves x U := by
    have ht := (Preserves.of_mem ha).mul hy
    rwa [inv_mul_cancel_right] at ht
  have hc : orbit hx ha n = 1 := by
    apply Subtype.ext
    rw [orbit_val, hxn, hyn, inv_one, mul_one]
    rfl
  let a : U := ⟨x*y⁻¹, ha⟩
  obtain ⟨m, hm⟩ := hp _ ha
  obtain ⟨u, hu⟩ := cyclic_step (conjMap hx) a (orbit hx ha) rfl (fun _ => rfl) hn hc
    ⟨m, Subtype.ext (show a.val ^ (2^m : ℕ) = 1 from hm)⟩
  have hv := Subgroup.mem_map_of_mem U.subtype hu
  rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top, U.range_subtype] at hv
  refine ⟨u.val, u.property, ?_⟩
  change u.val⁻¹ * (x * u.val * x⁻¹) * (x*y⁻¹) ∈ ⁅U,U⁆ at hv
  convert hv using 1
  group

end
end PhaseTwo.ABComplement
