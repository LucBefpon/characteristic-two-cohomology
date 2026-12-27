import PhaseTwo.ManuscriptSpringerFlow

/-!
# Each coefficient of a contracting curve is a regular function
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [Infinite K] {x : G.Point K}

theorem weight_arc (h : x ∈ F.T.rising η) {i : F.P} {b : A}
    (hb : b ∈ F.T.testWeights.eig G.diagonal i) :
    (arc h).eval b = X^(-Lattice.pair i η).toNat * Polynomial.C (x.eval b - G.ε b) +
      Polynomial.C (G.ε b) := by
  apply poly_units_ext
  intro z
  rw [← specializeAt_eval,at_unit,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_C]
  have ht := F.T.flow_weight hb η z x
  rcases le_or_gt 0 (Lattice.pair i η) with hi|hi
  · have hh := (F.T.rising_test.mp h) i b hb hi
    rw [hh,sub_self,mul_zero,zero_add]
    rw [hh,sub_self,mul_zero] at ht
    exact sub_eq_zero.mp ht
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast,
    Int.toNat_of_nonneg (by omega : -Lattice.pair i η ≥ 0),zpow_neg,← ht,sub_add_cancel]

theorem regular_coeff (F : G.Flag) (η : F.Y) (hn : 0 < n) (b : A) :
    ∃ d : A, ∀ (x : G.Point K) (h : x ∈ F.T.rising η), ((arc h).eval b).coeff n = x.eval d := by
  let s := F.T.diagonal_split
  let u (i : F.P) := s.proj i b
  let w (i : F.P) := (X^(-Lattice.pair i η).toNat : K[X]).coeff n
  refine ⟨∑ i ∈ s.support b, w i • (u i - algebraMap K A (G.ε (u i))),fun x h => ?_⟩
  conv_lhs => rw [← s.sum_proj b]
  rw [map_sum,finsetSum_coeff,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [weight_arc h (s.weight_proj i b),coeff_add,coeff_C,ite_eq_right hn.ne',
    add_zero,coeff_mul_C,map_smul,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]
  rfl

end
end PhaseTwo.ManuscriptSpringer
