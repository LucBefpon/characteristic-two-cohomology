import PhaseTwo.RootFieldSlice

/-! # Descent of every coefficient from descent of the derivative -/
namespace PhaseTwo.RootField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.Lattice CharTwo.AstraSprint Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {L : Type} [Field L] [Algebra K L]
    [CharP K 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : (G.extendField L).Flag} {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
    {a : F.P} {P : (G.extendField L).Point L[X]} (h : Path.Scaled F a P)
open KernelField

include hs h in
theorem slice_weight (d : F.Data) {n : ℕ} {z : G.lie} {u : L →ₗ[K] K}
    (hz : ∀ x : A, z.val.lin x = u ((P.eval ((1 : L) ⊗ₜ[K] x)).coeff n)) :
    F.T.Weight ((n : ℤ) • a) (vector L z) := by
  apply RootVector.of_projected d
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul c x =>
    rw [← Scalar.smul_one,map_smul,map_smul,map_smul,RootVector.projection hs,vector_eval,
      vector_eval,hz,hz,← RootVector.projection hs d,coefficient_proj h d]

include hs h in
theorem coefficients (d : F.Data) (hr : d.RootRank) (hd : d.NoDouble)
    (ha : a ∈ d.signedRoots)
    (h₁ : ∀ x : A, (P.eval ((1 : L) ⊗ₜ[K] x)).coeff 1 ∈ (algebraMap K L).range)
    (n : ℕ) (x : A) : (P.eval ((1 : L) ⊗ₜ[K] x)).coeff n ∈ (algebraMap K L).range := by
  let Q := G.restrictPoint L L[X] P
  have h₀ (z : A) : (Q.eval z).coeff 0 = algebraMap K L (G.ε z) := by
    rw [show Q = _ from rfl,G.restrictPoint_eval,h.zero,G.extendField_ε]
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hz : n = 0
    · subst n
      exact ⟨_,(h₀ x).symm⟩
    by_cases ho : n = 1
    · subst n
      exact h₁ x
    have hn : 2 ≤ n := by omega
    apply rational_of_slice h₀ (by omega : 0 < n) ih _ x
    intro u hu
    apply vector_injective L
    rw [show vector L (0 : G.lie) = 0 by rw [KernelField.vector,TensorProduct.tmul_zero,map_zero]]
    apply higher_weight_zero hr.support hd ha hn
    exact slice_weight hs h d (u := u) (slice_eval h₀ (by omega : 0 < n) ih hu)

end
end PhaseTwo.RootField

