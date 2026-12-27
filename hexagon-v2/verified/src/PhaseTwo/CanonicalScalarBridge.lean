import PhaseTwo.CanonicalFixed

/-! # Ascending an invariant generator by connectedness of the target -/
namespace PhaseTwo.CanonicalField
noncomputable section
open CharTwo CharTwo.Canonical CharTwo.Bar
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
    {e : R →+* S} {h : Scalar.Extends K L e}
variable {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra L S ℤ}
    {n m : ℕ} {i j : ℤ}
variable (p : Compatible h U V)

open CharTwo.AffineGroup
variable {A : Type} [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {Y : (G.extendField L).AlgebraAction S}
    (hx : Graded U X) (hy : Graded V Y)
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
variable [CharP L 2] [IsNoetherianRing R] (T : Internal V)

variable [Nontrivial R] [Nontrivial S]

theorem Compatible.fixed_up (hf : hy.FixedGenerator n j)
    (hc : ∀ x ∈ V.space 0, ∃ c : L, x = c • (1 : S))
    {w : Omega U n j} (hw : Generates w) :
    Generates (p.omegaUp T w) ∧ ∀ g, hy.omegaAction n j g (p.omegaUp T w) = p.omegaUp T w := by
  obtain ⟨z,hz,hg⟩ := hf
  exact ⟨p.geometric_generator T hz hc (ABCanonical.generator_ne hw),
    fixed_of_generator hy hz hg hc _⟩

theorem Compatible.dual_bijective (hs : hx.FixedGenerator n j) (hf : hy.FixedGenerator n j)
    (hc : ∀ x ∈ V.space 0, ∃ c : L, x = c • (1 : S)) (q : ℤ) :
    Function.Bijective (p.omegaChange T n q) := by
  obtain ⟨w,hw,_⟩ := hs
  have ht := p.omegaChange_bijective T (p.fixed_up hy T hf hc hw).1 (q-j)
  rwa [sub_add_cancel] at ht
end
end PhaseTwo.CanonicalField
