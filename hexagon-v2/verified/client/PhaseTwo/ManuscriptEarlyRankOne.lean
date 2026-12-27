import CharTwo.SymbolPGLInitial
import CharTwo.VertexOrbitPoints

/-!
# Order and the augmentation ideal in Example 7.4

On the Tate ring of PGL₂ the first and second order ideals agree.
Consequently the square of the augmentation ideal has order at least four.
The indicated quadratic generator has order exactly two.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    (G : AffineGroup K A)

def tateAugmentation : G.T →ₐ[K] K :=
  (involutionEval (G := G) 1 (one_pow 2)).comp G.evalT

theorem tateAugmentation_ker :
    RingHom.ker (tateAugmentation G) = G.F 1 := by
  ext z
  rw [RingHom.mem_ker]
  constructor
  · obtain ⟨a, rfl⟩ := Symbol.cls_surjective _ z
    intro h
    apply Symbol.cls_mem_F
    rw [pow_one, G.mem_m]
    exact h
  · rintro ⟨a, ha, rfl⟩
    rw [pow_one, G.mem_m] at ha
    exact ha

open CharTwo.PGL2
attribute [local instance] PGL2.finite_type

/-- Example 7.4. The representative on PGL₂ pulls back to b² on SL₂. -/
theorem example7_4_order (K : Type) [Field K] [CharP K 2] :
    (fixedPoly K (quadratic K 0 0)).val = q K ib ib ∧
    quadTate K 0 0 = Symbol.cls (group K).σ.toRingHom (fixedPoly K (quadratic K 0 0)) ∧
    (projection K).pullT (quadTate K 0 0) = SL2.tate K (MvPolynomial.X 0 ^ 2) ∧
    quadTate K 0 0 ∈ (group K).F 2 ∧ quadTate K 0 0 ∉ (group K).F 3 ∧
    quadTate K 0 0 ∉ (RingHom.ker (tateAugmentation (group K))) ^ 2 := by
  obtain ⟨h₂, h₃⟩ := quad_order K 0 0
  refine ⟨off_fixed K 0 0, tate_polynomial K _, ?_, h₂, h₃, ?_⟩
  · rw [pullT, quadTate, AlgEquiv.apply_symm_apply, pow_two]
    rfl
  · rw [tateAugmentation_ker, ← no_odd_steps K (show Odd 1 by decide), pow_two]
    intro h
    have h₄ := Symbol.F_mul (group K).σ.toRingHom (group K).m 2 2 h
    exact h₃ (Symbol.F_antitone _ _ (show 3 ≤ 2 + 2 by decide) h₄)

end
end PhaseTwo.Manuscript
