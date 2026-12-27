import CanonicalOrbitCartier
import CanonicalOrbitTangent
import PhaseTwo.ManuscriptVolumeRootFactor

/-!
# Scaling of the squared Cartier generator

The polynomial trace takes odd exponents and halves after subtracting one.
The polynomial pairing lowers degree by d n - j, so the squared operator
on the ring lowers degree by j. The calculation works for integer j.
-/

namespace CanonicalOrbit
noncomputable section
open CharTwo CharTwo.Vertex CharTwo.Vertex.Injective CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptVolume (Perfect)
open MvPolynomial
open scoped Classical
set_option autoImplicit false

variable {K R σ : Type} [Field K] [IsAlgClosed K] [CharP K 2]
  [CommRing R] [CharP R 2] [Fintype σ]
  [Algebra (MvPolynomial σ K) R] {f : R →ₗ[MvPolynomial σ K] MvPolynomial σ K}

open CharTwo.Canonical
open CharTwo.Canonical.Ambient (parameters parameters_eval wt wt_const)
open CharTwo.Vertex.Duality (Degree)
open PhaseTwo.ManuscriptVolume (Dilated unit_root)
open Commutator (squared squared_apply)

variable {d : ℕ} {i j q : ℤ}

theorem trace_weight {p : MvPolynomial σ K} (hp : p ∈ (parameters K σ d).space i)
    (hc : cartier K σ p ≠ 0) :
    ∃ b : ℤ, i = (d:ℤ)*Fintype.card σ + 2*b ∧ cartier K σ p ∈ (parameters K σ d).space b := by
  have he (a : σ →₀ ℕ) (ha : (cartier K σ p).coeff a ≠ 0) :
      i = (d:ℤ)*Fintype.card σ + 2*(wt (fun _ => d) a : ℤ) := by
    have hq := hp (topIndex σ + (2:ℕ)•a) (fun e => ha (by rw [cartier_coeff,e,map_zero]))
    rw [map_add,map_nsmul,smul_eq_mul,wt_const (topIndex σ),top_degree,
      Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at hq
    omega
  obtain ⟨a,ha⟩ : ∃ a, (cartier K σ p).coeff a ≠ 0 := by
    by_contra! hz
    apply hc
    apply MvPolynomial.ext
    exact hz
  refine ⟨_,he a ha,?_⟩
  intro u hu
  have h₁ := he a ha
  have h₂ := he u hu
  omega

omit [CharP K 2] [IsAlgClosed K] in
theorem unit_square (c : Kˣ) (i : ℤ) :
    (↑((c^2)^i) : K) = (↑(c^i) : K)^2 := by
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast c 2,← zpow_mul,← zpow_natCast (c^i) 2,
    ← zpow_mul,mul_comm]

theorem trace_scalar (p : MvPolynomial σ K) (c : Kˣ) (i : ℤ) :
    cartier K σ ((↑((c^2)^i) : K) • p) = (↑(c^i) : K) • cartier K σ p := by
  rw [unit_square,Algebra.smul_def,map_pow,cartier_mul,Algebra.smul_def]

variable [Algebra K R] [IsScalarTower K (MvPolynomial σ K) R]
    {U : IndexedAlgebra K R ℤ} {r : σ → R} {α : Kˣ → R ≃ₐ[K] R}
    (L : Internal U) (hs : Free.System K (Degree U) d r)
    (hα : ∀ i x, x ∈ U.space i ↔ ∀ c, α c x = (↑(c^i) : K) • x)
    (hr : ∀ p, algebraMap (MvPolynomial σ K) R p = aeval r p)

omit [CharP R 2] in
include L hs hα hr in
theorem trace_dilation (hd : Dilated α q f) (c : Kˣ) (x : R) :
    aeval r (cartier K σ (f (α (c^2) x))) =
      (↑(c^(q+(d:ℤ)*Fintype.card σ)) : K) • α (c^2) (aeval r (cartier K σ (f x))) := by
  obtain ⟨T,hT⟩ := L.decompose x
  rw [← hT,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hx := L.homogeneous i x
  rw [(hα _ _).mp hx,LinearMap.map_smul_of_tower,trace_scalar,map_smul]
  by_cases hz : cartier K σ (f (L.proj i x)) = 0
  · rw [hz,map_zero,map_zero,smul_zero,smul_zero]
  obtain ⟨b,hb,hb'⟩ := trace_weight ((dilated_degree L hs hα hr).mp hd _ _ hx) hz
  rw [(hα _ _).mp (parameters_eval U hb' hs.degree),smul_smul,← Units.val_mul,
    ← zpow_natCast c 2,← zpow_mul,← zpow_add]
  norm_num
  rw [show q+(d:ℤ)*Fintype.card σ+2*b = i by omega]

include L hs hα hr in
theorem operator_weight (hf : Perfect f) (hd : Dilated α ((d:ℤ)*Fintype.card σ-j) f)
    (c : Kˣ) (x : R) :
    operator hf (α (c^2) x) = (↑(c^j) : K) • α (c^2) (operator hf x) := by
  apply separates hf
  intro z
  obtain ⟨z,rfl⟩ := (α (c^2)).surjective z
  apply hs.injective
  rw [operator_spec,← map_pow,← map_mul,trace_dilation L hs hα hr hd,
    mul_smul_comm,LinearMap.map_smul_of_tower,← map_mul,map_smul]
  have he := hd (c^2) (z*operator hf x)
  rw [hr,hr,operator_spec] at he
  rw [he,smul_smul,← Units.val_mul,← zpow_natCast c 2,← zpow_mul,← zpow_add]
  congr 3
  omega

include L hs hα hr in
theorem square_weight (hf : Perfect f) (hd : Dilated α ((d:ℤ)*Fintype.card σ-j) f)
    (c : Kˣ) (x : R) :
    squared (operator hf) (α c x) = (↑(c^j) : K) • α c (squared (operator hf) x) := by
  obtain ⟨u,rfl⟩ := unit_root c (IsAlgClosed.exists_pow_nat_eq _ (by decide : 0 < 2))
  rw [squared_apply,squared_apply,operator_weight L hs hα hr hf hd,smul_pow,map_pow,
    unit_square]

#print axioms CanonicalOrbit.square_weight

end
end CanonicalOrbit
