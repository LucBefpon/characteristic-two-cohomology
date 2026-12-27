import PhaseTwo.ManuscriptChowNonzero
import PhaseTwo.Parity
import CharTwo.ScalarGroup

/-!
# Right multiplication and codimension-three pullback on affine groups
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open AffineGroup
variable {D : Type} [CommRing D] [Algebra F R] [Algebra F D]
    {G : AffineGroup F R}

def right (x : G.Point D) : Motion F R D where
  act {A} _ _ y s := ((⟨y⟩ : G.Point A) * Point.extend s x).eval
  rev {A} _ _ y s := ((⟨y⟩ : G.Point A) * (Point.extend s x)⁻¹).eval
  cancel {A} _ _ y s := by
    change (((⟨y⟩ : G.Point A) * (Point.extend s x)⁻¹) * Point.extend s x).eval = _
    rw [inv_mul_cancel_right]
  inverse {A} _ _ y s := by
    change (((⟨y⟩ : G.Point A) * Point.extend s x) * (Point.extend s x)⁻¹).eval = _
    rw [mul_inv_cancel_right]
  natural {A B} _ _ _ _ f y s := by
    exact congrArg Point.eval (map_mul (Point.extend f) (⟨y⟩ : G.Point A) (Point.extend s x))

theorem right_id (x : G.Point D) : (right x).translated G.ε = x.eval := by
  change ((1 : G.Point D) * x).eval = x.eval
  rw [one_mul]

def changeBound {d d' : Bounds D} (h : d = d') : Chow F d ≃ₗ[ℤ] Chow F d' := by
  cases h
  exact LinearEquiv.refl _ _

/-- The map to the reduced fixed locus and the induced homomorphism on
codimension-three classes. The comparison with zero cycles uses equality
of the two dimension bounds on the given threefold. -/
def Detected (G : AffineGroup F R) (D : Type) [CommRing D] [Algebra F D] : Prop :=
  ∃ (ι : G.Involutions →ₐ[F] D) (h : codimThree F D = zeroBounds F D)
    (S : Paths F R) (φ : CH3 F R →ₗ[ℤ] CH3 F D),
    G.ε ∈ S.points ∧ φ ≠ 0 ∧ (right (G := G) ⟨ι.comp (Inversion.restrict G.σ)⟩).Pullback S
      ((changeBound h).toLinearMap.comp φ)

end
end PhaseTwo.ManuscriptChow
