import PhaseTwo.CanonicalRational
import PhaseTwo.ABCanonicalAction

/-! # The canonical line is a trivial representation over any field -/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}

theorem generator_span (hw : Generates w)
    (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R))
    (x : Omega U D p) : ∃ c : K, x = c • w := by
  obtain ⟨c,hc⟩ := hc _ ((hw.equivTo 0 p (zero_add p)).symm x).property
  refine ⟨c,decode_injective hw (zero_add p) ?_⟩
  rw [map_smul,decode_generator]
  exact hc

theorem fixed_line {h : Graded U X}
    (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) (r : h.RationalShift D p) :
    ∃! Y : G.Representation (Omega U D p),
      (∀ g x, Y.onPoints g x = h.omegaAction D p g x) ∧
      (∀ x, Y.coact x = x ⊗ₜ[K] (1 : A)) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S)
        (x : S ⊗[K] Omega U D p), Y.onTest S g x = x := by
  obtain ⟨w,hw,Y,hY,hco,_⟩ := r
  have ht (x : Omega U D p) : Y.coact x = x ⊗ₜ[K] (1 : A) := by
    obtain ⟨c,rfl⟩ := generator_span hw hc x
    rw [map_smul,hco,TensorProduct.smul_tmul']
  refine ⟨Y,⟨hY,ht,ABCanonical.trivial_test ht⟩,fun Z hZ => ?_⟩
  exact Bar.FiniteGroup.Comodule.ext fun x => (hZ.2.1 x).trans (ht x).symm

end PhaseTwo.CanonicalField
