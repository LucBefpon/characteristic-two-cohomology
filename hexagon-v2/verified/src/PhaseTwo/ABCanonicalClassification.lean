import PhaseTwo.ABCanonicalAction

/-! # Every grading shift and the scheme action -/

namespace PhaseTwo.ABCanonical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] {U : IndexedAlgebra K R ℤ}
  {G : AffineGroup K A} {X : G.AlgebraAction R} {D : ℕ} {p : ℤ}

/-- All homogeneous generators, including the integer-degree quantifier.
No alternative shift, including a negative one, gives a generator. -/
structure Classification (hx : Graded U X) (D : ℕ) (p : ℤ) : Prop where
  line : ∃ w : Omega U D p, Generates w ∧
    ∀ z : Omega U D p, ∃! c : K, z = c • w
  generators : ∀ j : ℤ, ∀ z : Omega U D j,
    Generates z ↔ j = p ∧ z ≠ 0
  below : ∀ j : ℤ, j < p → ∀ z : Omega U D j, z = 0
  total : ∃! Y : G.Representation (sections U D),
    ∀ g z j, (Y.onPoints g z).val j = hx.omegaAction D j g (z.val j)
  scheme : ∃! Y : G.Representation (Omega U D p),
    (∀ g x, Y.onPoints g x = hx.omegaAction D p g x) ∧
    (∀ x, Y.coact x = x ⊗ₜ[K] (1 : A)) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S)
      (x : S ⊗[K] Omega U D p), Y.onTest S g x = x

theorem classification [Nontrivial R] {hx : Graded U X} {L : Internal U}
    (sep : G.separating) (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R))
    (hp : ∀ i : ℤ, i < 0 → U.space i = ⊥)
    (h : hx.ModuleShift L D p) (r : hx.RationalShift D p) : Classification hx D p := by
  have hy := unique_action sep h
  have ht := fixed_line sep hc r
  obtain ⟨w, hw, _⟩ := r
  exact ⟨⟨w, hw, unique_scalar hw hc⟩, generates_iff hw hc hp, vanishes hw hp, hy, ht⟩

end
end PhaseTwo.ABCanonical
