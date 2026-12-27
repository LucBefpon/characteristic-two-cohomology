import PhaseTwo.RootVectorProjection

/-! # Rational vectors spanning geometric root lines for a split torus -/

namespace PhaseTwo.RootVector
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
open CharTwo.Lattice
open KernelField
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [IsAlgClosed L] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    {a : F.P} {v : (G.extendField L).lie}

/-- A one-dimensional geometric Lie weight space contains a nonzero
K-vector. The chart is tested on the split torus after extension to L,
so the assertion also applies when K is a finite field. -/
theorem rational (red : G.Reductive)
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    (a : F.P) {v : (G.extendField L).lie} (hv : v ≠ 0) (hw : F.T.Weight a v)
    (hspan : ∀ w, F.T.Weight a w → ∃ t : L, w = t • v) :
    ∃ (t : Lˣ) (z : G.lie), (t : L) • v = vector L z := by
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  obtain ⟨p,hp⟩ := HeightConjugate.slice_ne hv
  obtain ⟨c,hc⟩ := hspan _ (slice_weight hs d hw p)
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    apply hp
    apply vector_injective L
    rw [hc,KernelField.vector,TensorProduct.tmul_zero,map_zero]
  exact ⟨Units.mk0 c hn,HeightConjugate.slice p v,hc.symm⟩
end
end PhaseTwo.RootVector
