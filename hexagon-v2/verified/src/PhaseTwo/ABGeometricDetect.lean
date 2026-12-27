import PhaseTwo.ABReviewUnique

/-! # One extension field suffices to detect scheme equivariance -/

namespace PhaseTwo.ABGeometric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {E : Type} [Field E] [Algebra K E]
    {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- The point group of E separates K-coefficients if the extended group
has separating E-points. -/
theorem points (sep : (G.extendField E).separating) {a b : A}
    (h : ∀ g : G.Point E, g.eval a = g.eval b) : a = b := by
  apply FamilyFields.includeRight_injective K E A
  apply sep
  exact fun g => h (G.restrictPoint E E g)

/-- Extract a coefficient after specializing an action in one variable. -/
theorem extract (g : G.Point E) (u : M →ₗ[K] K) (t : M ⊗[K] A) :
    slice u (TensorProduct.comm K E M (Representation.specialize g.eval.toLinearMap t)) =
      g.eval (slice u t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
  | tmul m a =>
    rw [Representation.specialize_tmul, TensorProduct.comm_tmul, slice_tmul, slice_tmul, map_smul]
    rfl

theorem detect (sep : (G.extendField E).separating) {x y : M ⊗[K] A}
    (h : ∀ g : G.Point E, Representation.specialize g.eval.toLinearMap x =
                          Representation.specialize g.eval.toLinearMap y) : x = y := by
  apply slice_ext
  intro u
  apply points sep
  intro g
  rw [← extract, ← extract, h]

theorem specialize_map (g : G.Point E) (f : M →ₗ[K] N) (t : M ⊗[K] A) :
    Representation.specialize g.eval.toLinearMap (TensorProduct.map f LinearMap.id t) =
      f.baseChange E (Representation.specialize g.eval.toLinearMap t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul m a =>
    rw [TensorProduct.map_tmul, Representation.specialize_tmul, Representation.specialize_tmul,
      LinearMap.baseChange_tmul]
    rfl

/-- Equivariance on E-points detects all tests, including nonreduced algebras.
There is no finite-dimensionality assumption on either representation. -/
theorem test_iff (sep : (G.extendField E).separating)
    (V : G.Representation M) (W : G.Representation N) (f : M →ₗ[K] N) :
    Representation.TestMap V W f ↔
      ∀ (g : G.Point E) (x : E ⊗[K] M),
        W.onTest E g (f.baseChange E x) = f.baseChange E (V.onTest E g x) := by
  refine ⟨fun h => h E, ?_⟩
  intro h
  apply (Representation.intertwines_test _ _ _).mp
  intro m
  apply detect sep
  intro g
  have e := h g ((1 : E) ⊗ₜ[K] m)
  rw [LinearMap.baseChange_tmul, Representation.onTest_tmul, Representation.onTest_tmul,
    one_smul, one_smul] at e
  rw [specialize_map]
  exact e

end
end PhaseTwo.ABGeometric
