import PhaseTwo.ABCanonicalLine

/-! # Scheme action on the canonical line and on the section module -/

namespace PhaseTwo.ABCanonical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] {U : IndexedAlgebra K R ℤ}
  {G : AffineGroup K A} {X : G.AlgebraAction R} {D : ℕ} {p : ℤ}

/-- Every tensor in the scalar extension of a trivial representation is fixed. -/
theorem trivial_test {M : Type} [AddCommGroup M] [Module K M] {Y : G.Representation M}
    (h : ∀ v, Y.coact v = v ⊗ₜ[K] (1 : A))
    (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (x : S ⊗[K] M) :
    Y.onTest S g x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul s v =>
    rw [Representation.onTest_tmul, h, Representation.specialize_tmul,
      show g.eval.toLinearMap 1 = 1 from map_one g.eval,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The action on the entire direct sum is uniquely determined by its specified
action on the graded dual of top local cohomology. -/
theorem unique_action (sep : G.separating) {hx : Graded U X} {L : Internal U}
    (h : hx.ModuleShift L D p) :
    ∃! Y : G.Representation (sections U D),
      ∀ g z j, (Y.onPoints g z).val j = hx.omegaAction D j g (z.val j) := by
  obtain ⟨_, _, _, _, Y, _, _, _, _, _, hY, _⟩ := h
  refine ⟨Y, hY, ?_⟩
  intro Z hZ
  apply Representation.equals_on_points sep
  intro g z
  exact Subtype.ext (funext fun j => (hZ g z j).trans (hY g z j).symm)

/-- Scheme-level invariance on the whole first nonvanishing piece. -/
theorem fixed_line (sep : G.separating) [Nontrivial R] {hx : Graded U X}
    (hc : ∀ x ∈ U.space 0, ∃ c : K, x = c • (1 : R)) (h : hx.RationalShift D p) :
    ∃! Y : G.Representation (Omega U D p),
      (∀ g x, Y.onPoints g x = hx.omegaAction D p g x) ∧
      (∀ x, Y.coact x = x ⊗ₜ[K] (1 : A)) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S)
        (x : S ⊗[K] Omega U D p), Y.onTest S g x = x := by
  obtain ⟨w, hw, Y, hY, hco, _⟩ := h
  have ht (x : Omega U D p) : Y.coact x = x ⊗ₜ[K] (1 : A) := by
    obtain ⟨c, rfl, _⟩ := unique_scalar hw hc x
    rw [map_smul, hco, TensorProduct.smul_tmul']
  refine ⟨Y, ⟨hY, ht, trivial_test ht⟩, ?_⟩
  intro Z hZ
  exact Representation.equals_on_points sep
    (fun g x => (hZ.1 g x).trans (hY g x).symm)


end
end PhaseTwo.ABCanonical
