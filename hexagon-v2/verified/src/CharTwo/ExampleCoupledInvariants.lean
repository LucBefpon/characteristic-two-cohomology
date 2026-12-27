import CharTwo.ExampleCoupledCoordinates
import CharTwo.SymbolPGLInvariants
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Exact μ₂^diag scheme invariants on SL₂ × SL₂

Scaling all 8 matrix entries by `1 + ε` over the dual numbers detects
the odd-total-degree summand on `SL2.Coord K ⊗[K] SL2.Coord K`. This
characterizes `Coupled.even K` as the exact scheme invariants under
the diagonal central `μ₂`.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup AffineGroup.DualTest Symbol.Jets Polynomial

variable (K : Type) [Field K] [CharP K 2]

def centerScale : A2 K →ₐ[K] Trunc (A2 K) 2 := by
  let := S2_char K
  let t := 1 + epsilon (A2 K)
  let f : A2 K →ₐ[K] Trunc (A2 K) 2 := IsScalarTower.toAlgHom K (A2 K) (Trunc (A2 K) 2)
  have ht : t * t = 1 := by
    rw [← pow_two, show t = 1 + epsilon (A2 K) from rfl, AffineGroup.add_sq K,
      one_pow, pow_two (epsilon (A2 K)), epsilon_square, add_zero]
  have hd1 : (t * f (a1 K)) * (t * f (e1 K)) - (t * f (b1 K)) * (t * f (c1 K)) = 1 := by
    have h1 := congrArg f.toRingHom (det1 K)
    rw [map_sub, map_mul, map_mul, map_one] at h1
    rw [mul_mul_mul_comm t (f (a1 K)), mul_mul_mul_comm t (f (b1 K)), ht, one_mul, one_mul]
    exact h1
  have hd2 : (t * f (a2 K)) * (t * f (e2 K)) - (t * f (b2 K)) * (t * f (c2 K)) = 1 := by
    have h2 := congrArg f.toRingHom (det2 K)
    rw [map_sub, map_mul, map_mul, map_one] at h2
    rw [mul_mul_mul_comm t (f (a2 K)), mul_mul_mul_comm t (f (b2 K)), ht, one_mul, one_mul]
    exact h2
  exact evaluateS2 K
    (SL2.matrix (t * f (a1 K)) (t * f (b1 K)) (t * f (c1 K)) (t * f (e1 K)) hd1)
    (SL2.matrix (t * f (a2 K)) (t * f (b2 K)) (t * f (c2 K)) (t * f (e2 K)) hd2)

theorem scale_gen (g : GenIdx) :
    centerScale K (gen K g) =
      (1 + epsilon (A2 K)) * IsScalarTower.toAlgHom K (A2 K) (Trunc (A2 K) 2) (gen K g) := by
  rcases g with ⟨k, ⟨i, j⟩⟩
  fin_cases k
  · change centerScale K (x1 K (i, j)) = _
    rw [centerScale, evalS2_x1]
    fin_cases i <;> fin_cases j <;> rfl
  · change centerScale K (x2 K (i, j)) = _
    rw [centerScale, evalS2_x2]
    fin_cases i <;> fin_cases j <;> rfl

theorem scale_cut (g : GenIdx) :
    centerScale K (gen K g) = cut K 2 (C (gen K g) + X * C (gen K g)) := by
  rw [scale_gen, add_mul, one_mul, map_add, map_mul]
  rfl

theorem scale_origin (z : A2 K) : origin K (A2 K) (centerScale K z) = z := by
  induction z using gen_induction K with
  | scalar r =>
    change origin K (A2 K) (centerScale K (algebraMap K (A2 K) r)) = algebraMap K (A2 K) r
    rw [(centerScale K).commutes r, (origin K (A2 K)).commutes r]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul u g hu =>
    rw [map_mul, map_mul, hu, scale_cut, DualTest.origin_cut, coeff_add, coeff_C_zero,
      coeff_X_mul_zero, add_zero]

def odd : A2 K →ₗ[K] A2 K := (DualTest.slope K (A2 K)).comp (centerScale K).toLinearMap

theorem odd_gen (g : GenIdx) : odd K (gen K g) = gen K g := by
  change DualTest.slope K (A2 K) (centerScale K (gen K g)) = _
  rw [scale_cut, slope_cut, coeff_add, coeff_X_mul, coeff_C_zero, coeff_C,
    ite_eq_right one_ne_zero, zero_add]

theorem odd_mul (z w : A2 K) : odd K (z * w) = z * odd K w + w * odd K z := by
  change DualTest.slope K (A2 K) (centerScale K (z * w)) = _
  rw [map_mul, DualTest.slope_mul, scale_origin, scale_origin]
  rfl

theorem odd_one : odd K 1 = 0 := by
  have h := odd_mul K 1 1
  have h1 : (1 : A2 K) * 1 = 1 := by ring
  have h2 : (1 : A2 K) * odd K 1 + 1 * odd K 1 = odd K 1 + odd K 1 := by ring
  rw [h1, h2, twice K] at h
  exact h

theorem odd_scalar (r : K) : odd K (Algebra.ofId K (A2 K) r) = 0 := by
  have hr : Algebra.ofId K (A2 K) r = r • (1 : A2 K) :=
    Algebra.algebraMap_eq_smul_one (R := K) (A := A2 K) r
  rw [hr, map_smul, odd_one K, smul_zero]

theorem odd_even (z : Coord K) : odd K (incl K z) = 0 := by
  induction z using q_induction K with
  | gen_case g h => rw [incl_q, odd_mul, odd_gen, odd_gen, mul_comm (gen K h), twice K]
  | scalar r => rw [AlgHom.commutes]; exact odd_scalar K r
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul a b ha hb =>
    rw [map_mul, odd_mul, ha, hb]
    ring

theorem decompose (z : A2 K) :
    z - odd K z ∈ even K ∧ ∀ g : GenIdx, odd K z * gen K g ∈ even K := by
  let := S2_char K
  induction z using gen_induction K with
  | scalar r =>
    rw [odd_scalar, sub_zero]
    refine ⟨(even K).algebraMap_mem r, fun g => ?_⟩
    have h0 : (0 : A2 K) * gen K g = 0 := by ring
    rw [h0]
    exact (even K).zero_mem
  | add z w hz hw =>
    rw [map_add, add_sub_add_comm]
    refine ⟨(even K).add_mem hz.1 hw.1, fun g => ?_⟩
    have hadd : (odd K z + odd K w) * gen K g = odd K z * gen K g + odd K w * gen K g := by ring
    rw [hadd]
    exact (even K).add_mem (hz.2 g) (hw.2 g)
  | mul z g hz =>
    have h : odd K (z * gen K g) = (z - odd K z) * gen K g := by
      rw [odd_mul, odd_gen]
      have hsub : z - odd K z = z + odd K z := CharTwo.sub_eq_add z (odd K z)
      rw [hsub]
      ring
    rw [h]
    have h1 : z * gen K g - (z - odd K z) * gen K g = odd K z * gen K g := by ring
    rw [h1]
    refine ⟨hz.2 g, fun h' => ?_⟩
    have h2 : (z - odd K z) * gen K g * gen K h' = (z - odd K z) * (gen K g * gen K h') := by ring
    rw [h2]
    exact (even K).mul_mem hz.1 (q_mem K g h')

theorem mem_even (z : A2 K) : z ∈ even K ↔ odd K z = 0 := by
  refine ⟨fun hz => odd_even K ⟨z, hz⟩, fun hz => ?_⟩
  have h := (decompose K z).1
  rwa [hz, sub_zero] at h

theorem square_even (z : A2 K) : z ^ 2 ∈ even K := by
  rw [mem_even, pow_two, odd_mul, twice K]

/-- Invariance under diagonal central `μ₂` scaling `(t, t) • (g₁, g₂)`
for any `t ∈ R` with `t² = 1`, over all commutative `K`-algebras `R`. -/
def DiagCentralInvariant (z : A2 K) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (f g : A2 K →ₐ[K] R) (t : R), t ^ 2 = 1 →
    (∀ u : GenIdx, g (gen K u) = t * f (gen K u)) → g z = f z

/-- Equivalent formulation using `rootsOfUnity 2 R`. -/
def RootsOfUnityInvariant (z : A2 K) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (f g : A2 K →ₐ[K] R) (t : rootsOfUnity 2 R),
    (∀ u : GenIdx, g (gen K u) = ((t : Rˣ) : R) * f (gen K u)) → g z = f z

theorem diag_central_invariant_iff (z : A2 K) : DiagCentralInvariant K z ↔ z ∈ even K := by
  constructor
  · intro hz
    apply (mem_even K z).mpr
    let f : A2 K →ₐ[K] Trunc (A2 K) 2 :=
      IsScalarTower.toAlgHom K (A2 K) (Trunc (A2 K) 2)
    have he := hz _ f (centerScale K) (1 + epsilon (A2 K))
      (by rw [AffineGroup.add_sq K, one_pow, pow_two (epsilon (A2 K)), epsilon_square, add_zero])
      (scale_gen K)
    change DualTest.slope K (A2 K) (centerScale K z) = 0
    rw [he]
    change DualTest.slope K (A2 K) (cut K 2 (C z)) = 0
    rw [slope_cut, coeff_C, ite_eq_right one_ne_zero]
  · intro hz R _ _ f g t ht h
    have he : g.comp (incl K) = f.comp (incl K) := by
      apply hom_ext
      intro u v
      rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_q, map_mul, map_mul, h, h,
        mul_mul_mul_comm, ← pow_two, ht, one_mul]
    exact DFunLike.congr_fun he ⟨z, hz⟩

theorem rootsOfUnity_invariant_iff (z : A2 K) : RootsOfUnityInvariant K z ↔ z ∈ even K := by
  constructor
  · intro hz
    apply (mem_even K z).mpr
    let f : A2 K →ₐ[K] Trunc (A2 K) 2 :=
      IsScalarTower.toAlgHom K (A2 K) (Trunc (A2 K) 2)
    have ht2 : (1 + epsilon (A2 K)) ^ 2 = 1 := by
      rw [AffineGroup.add_sq K, one_pow, pow_two (epsilon (A2 K)), epsilon_square, add_zero]
    let u : (Trunc (A2 K) 2)ˣ :=
      ⟨1 + epsilon (A2 K), 1 + epsilon (A2 K), (pow_two _).symm.trans ht2, (pow_two _).symm.trans ht2⟩
    let t : rootsOfUnity 2 (Trunc (A2 K) 2) :=
      ⟨u, (mem_rootsOfUnity 2 u).mpr (Units.ext ht2)⟩
    have he := hz _ f (centerScale K) t (scale_gen K)
    change DualTest.slope K (A2 K) (centerScale K z) = 0
    rw [he]
    change DualTest.slope K (A2 K) (cut K 2 (C z)) = 0
    rw [slope_cut, coeff_C, ite_eq_right one_ne_zero]
  · intro hz R _ _ f g t h
    have ht2 : (((t : Rˣ) : R)) ^ 2 = 1 := by
      have hm := (mem_rootsOfUnity 2 (t : Rˣ)).mp t.prop
      exact (Units.val_pow_eq_pow_val (t : Rˣ) 2).symm.trans (congrArg Units.val hm)
    exact (diag_central_invariant_iff K z).mpr hz R f g ((t : Rˣ) : R) ht2 h

end
end CharTwo.Coupled
