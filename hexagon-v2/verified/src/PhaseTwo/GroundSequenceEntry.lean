import PhaseTwo.GroundFiltrationSplit

/-! # Extending rational inverse matrix coefficients along an injection -/

namespace PhaseTwo.GroundSequence
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}
open GroundFiltration UpperField HeightKernel Module
variable {D E : Type} [AddCommGroup D] [Module K D] [AddCommGroup E] [Module L E]
    {W : G.frobeniusTwist.Representation D} {Y : (G.extendField L).Representation E}
    {j : M →ₗ[K] D} {m : ℤ}


theorem entry_extend {r : ℕ} (τ : (splitTorus K r).Hom G.frobeniusTwist) (μ : Lattice r)
    (hj : V.TestMap W j) (u : M →ₗ[K] K) {a : D →ₗ[K] M} (ha : a.comp j = LinearMap.id) (x : M) :
    entry τ W μ (u.comp a) (j x) = entry τ V μ u x := by
  have h := (Representation.intertwines_test _ _ _).mpr hj
  have ht : ((u.comp a).comp (GroundFiltration.project τ W μ)).comp j =
      u.comp (GroundFiltration.project τ V μ) := by
    ext y
    have he : GroundFiltration.project τ W μ (j y) = j (GroundFiltration.project τ V μ y) :=
      (Bar.FiniteGroup.intertwines_all _ _ _).mp h _ _
    simp only [LinearMap.comp_apply,he]
    exact congrArg u (LinearMap.congr_fun ha _)
  change G.frobeniusTwist.σ (CharTwo.slice _ (W.coact (j x))) =
    G.frobeniusTwist.σ (CharTwo.slice _ (V.coact x))
  rw [h x,← ht]
  exact congrArg G.frobeniusTwist.σ (CharTwo.slice_map j _ _)
end
end PhaseTwo.GroundSequence
