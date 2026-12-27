import PhaseTwo.SplitOpen
import CharTwo.SymbolWeylFinite

/-! # Uniform Laurent support for all conjugates of a torus chart -/
namespace PhaseTwo.SplitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
open Algebra.TensorProduct

variable {L B : Type} [Field L] [CommRing B] [Algebra L B]
    {Y : AffineGroup L B} (F : Y.Flag)

theorem expansion (a : B) :
    ∃ (s : Finset F.P) (v : F.P → B), ∀ (g : Y.Point L) (t : TorusPoints L F.rank),
      (((Isomorphism.inner g).moveFlag F).T.τ t).eval a =
        ∑ i ∈ s, g.eval (v i) * (character i t : L) := by
  obtain ⟨s,v,hv⟩ := F.T.expand (TensorProduct.comm L B B (Y.conjugationMap a))
  refine ⟨s,v,fun g t => ?_⟩
  have e := congrArg g.eval (hv s (Finset.Subset.refl _) t)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  conv_rhs => enter [2,i]; rw [mul_comm]
  rw [e]
  change ((conjugate g).point (F.T.τ t)).eval a = _
  rw [conjugate_at,← Y.conjugation_eval (F.T.τ t).eval g]
  change productMap (F.T.τ t).eval g.eval (Y.conjugationMap a) = _
  generalize Y.conjugationMap a = b
  induction b using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    rw [TensorProduct.comm_tmul,Bar.FiniteGroup.slice_simple,map_smul,productMap_apply_tmul]
    rfl

theorem character_power {r : ℕ} (i : Lattice r) (t : TorusPoints L r) (n : ℕ) :
    (character i (t^n) : L) = (character i t : L)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,character_one,Units.val_one]
  | succ n ih => rw [pow_succ,pow_succ,character_mul,Units.val_mul,ih]

end
end PhaseTwo.SplitField
