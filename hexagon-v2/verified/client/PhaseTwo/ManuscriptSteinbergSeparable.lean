import PhaseTwo.ManuscriptSteinbergLaurent
import PhaseTwo.ManuscriptSpringerSeparable

/-! # The conjugate torus over the separable closure in arbitrary positive characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open scoped TensorProduct

variable {L : Type} [Field L] [Algebra K L] {Y : (G.extendField L).Flag} {D : Y.Data}

theorem separable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra.IsAlgebraic K L]
    [IsAlgClosed L] [Algebra.FiniteType K A] (hs : SmoothConnected G) (g : Geometry D) :
    ∃ y : (G.extendField L).Point L, ∀ a : A, ∃ (s : Finset Y.P) (c : Y.P → L),
      (∀ i ∈ s, c i ∈ separableClosure K L) ∧
      ∀ t, (y * Y.T.τ t * y⁻¹).eval (1 ⊗ₜ[K] a) = ∑ i ∈ s, c i * (character i t : L) := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective p
  let := (hs.extend L).domain p
  obtain ⟨y,hy⟩ := Rational.moved p g
    (fun _ h => _root_.PhaseTwo.ManuscriptSpringer.separable_dense (L := L) p hs h)
  refine ⟨y⁻¹,fun a => ?_⟩
  obtain ⟨s,c,hc,ht⟩ := hy a
  refine ⟨s,c,hc,fun t => ?_⟩
  rw [inv_inv,← conjugate_at]
  exact ht t

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
