import PhaseTwo.CartanStarTower

/-! # Compatibility of a ground action with semilinear transport on geometric points -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open GaloisAction
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}

def test (V : G.AlgebraAction R) (L : Type) [Field L] [Algebra K L] :
    (G.extendField L).Point L →* Module.End L (L ⊗[K] R) :=
  (V.rep.onTest L).comp (G.restrictPoint L L).toMonoidHom

theorem test_apply (V : G.AlgebraAction R) {L : Type} [Field L] [Algebra K L]
    (g : (G.extendField L).Point L) (x : L ⊗[K] R) :
    test V L g x = V.rep.onTest L (G.restrictPoint L L g) x := rfl

theorem test_stable (V : G.AlgebraAction R) {L : Type} [Field L] [Algebra K L]
    (g : (G.extendField L).Point L) {f : Module.End K R} (hf : V.rep.Intertwines V.rep f)
    {x : L ⊗[K] R} (hx : f.baseChange L x = x) :
    f.baseChange L (test V L g x) = test V L g x := by
  rw [test_apply,← (Representation.intertwines_test _ _ _).mp hf,hx]

theorem test_ne_zero (V : G.AlgebraAction R) {L : Type} [Field L] [Algebra K L]
    (g : (G.extendField L).Point L) {x : L ⊗[K] R} (hx : x ≠ 0) :
    test V L g x ≠ 0 := by
  intro h
  apply hx
  have he := congrArg (test V L g⁻¹) h
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he


variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
    {τ : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
variable (h : ∀ c, σ (algebraMap E L c) = algebraMap E L (τ c))
include h

theorem move_eval (g : ((G.extendField E).extendField L).Point L) (a : E ⊗[K] A) :
    ((G.extendField E).restrictPoint L L ((move G E σ).points g)).eval (permute τ a) =
      σ (((G.extendField E).restrictPoint L L g).eval a) := by
  have he := (move G E σ).eval g ((1:L) ⊗ₜ[E] a)
  change ((move G E σ).points g).eval (lift E σ _) = _ at he
  rwa [lift_tmul h,map_one] at he

theorem specialize_move (g : ((G.extendField E).extendField L).Point L)
    (z : (E ⊗[K] R) ⊗[E] (E ⊗[K] A)) :
    Representation.specialize
      ((G.extendField E).restrictPoint L L ((move G E σ).points g)).eval.toLinearMap
        (TensorProduct.map (semi τ) (semi τ) z) =
      lift E σ (Representation.specialize ((G.extendField E).restrictPoint L L g).eval.toLinearMap z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x a =>
    rw [TensorProduct.map_tmul,Representation.specialize_tmul,Representation.specialize_tmul,
      lift_tmul h,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply]
    change ((G.extendField E).restrictPoint L L ((move G E σ).points g)).eval (permute τ a)
      ⊗ₜ[E] permute τ x = _
    rw [move_eval h]

theorem test_move (V : G.AlgebraAction R) (g : ((G.extendField E).extendField L).Point L)
    (x : E ⊗[K] R) :
    test (HeightField.action E V) L ((move G E σ).points g) ((1:L) ⊗ₜ[E] permute τ x) =
      lift E σ (test (HeightField.action E V) L g ((1:L) ⊗ₜ[E] x)) := by
  rw [test_apply,test_apply,Representation.onTest_tmul,Representation.onTest_tmul,
    one_smul,one_smul,permute_coaction,specialize_move h]

end
end PhaseTwo.CartanStar
