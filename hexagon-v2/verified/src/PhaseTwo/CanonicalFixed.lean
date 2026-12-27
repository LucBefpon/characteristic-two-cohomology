import PhaseTwo.CanonicalFieldAction
import PhaseTwo.CanonicalGenerator

/-!
# Descent of a fixed generator

For a connected grading, a fixed homogeneous generator makes the
whole generating line trivial. Descend this equality directly on
the dual of local cohomology.
-/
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

variable [Nontrivial S]

omit [CharP L 2] in
theorem fixed_of_generator {v : Omega V n j} (hv : Generates v)
    (hg : ∀ g, hy.omegaAction n j g v = v)
    (hc : ∀ x ∈ V.space 0, ∃ c : L, x = c • (1 : S))
    (w : Omega V n j) (g : (G.extendField L).Point L) :
    hy.omegaAction n j g w = w := by
  obtain ⟨c,rfl,_⟩ := ABCanonical.unique_scalar hv hc w
  rw [map_smul,hg]

include p T he in
theorem Compatible.fixed_generator (hv : hy.FixedGenerator n j)
    (hc : ∀ x ∈ V.space 0, ∃ c : L, x = c • (1 : S)) :
    hx.FixedGenerator n j := by
  obtain ⟨z,hz,hg⟩ := hv
  obtain ⟨w,hw,_⟩ := p.generator_exists T hz hc
  exact ⟨w,hw,p.fixed_descend hx hy he T w (fixed_of_generator hy hz hg hc _)⟩

end
end PhaseTwo.CanonicalField
