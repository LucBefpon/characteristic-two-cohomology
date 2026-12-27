import PhaseTwo.CanonicalDualChange
import PhaseTwo.ABCanonicalLine

/-!
# Descent of the generating line of a graded canonical module

Over the extension field every nonzero vector in the generating
degree is itself a generator. Some coefficient of a geometric generator
is nonzero on a class from the ground field. The resulting ground-field
functional generates, even over finite or imperfect fields.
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

variable [CharP L 2] [IsNoetherianRing R] (T : Internal V)

include p T in
theorem Compatible.nonzero_down {z : Omega V n j} (hz : z ≠ 0) :
    ∃ w : Omega U n j, w ≠ 0 := by
  by_contra hno
  apply hz
  apply p.dual_ext T
  intro x
  by_contra hx
  have hx' : z (p.localUp n (-j) x) ≠ 0 := hx
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K hx'
  apply hno
  refine ⟨p.omegaDown u n j z,fun he => (one_ne_zero : (1 : K) ≠ 0) ?_⟩
  exact hu.symm.trans (LinearMap.congr_fun he x)

theorem Compatible.omega_ne {w : Omega U n j} (hw : w ≠ 0) : p.omegaUp T w ≠ 0 := by
  intro he
  apply hw
  apply LinearMap.ext
  intro x
  apply (algebraMap K L).injective
  rw [← p.omega_eval T,he,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

variable [Nontrivial S]

theorem Compatible.geometric_generator {z : Omega V n j} (hz : Generates z)
    (hc : ∀ x ∈ V.space 0, ∃ c : L, x = c • (1 : S))
    {w : Omega U n j} (hw : w ≠ 0) : Generates (p.omegaUp T w) :=
  (ABCanonical.generates_iff_ne hz hc _).mpr (p.omega_ne T hw)

include T in
theorem Compatible.generator_exists {z : Omega V n j} (hz : Generates z)
    (hc : ∀ x ∈ V.space 0, ∃ c : L, x = c • (1 : S)) :
    ∃ w : Omega U n j, Generates w ∧ Generates (p.omegaUp T w) := by
  obtain ⟨w,hw⟩ := p.nonzero_down T (ABCanonical.generator_ne hz)
  have hgen := p.geometric_generator T hz hc hw
  exact ⟨w,p.generates_descend T hgen,hgen⟩

end
end PhaseTwo.CanonicalField
