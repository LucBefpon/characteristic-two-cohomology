import PhaseTwo.ManuscriptChowRealize
import PhaseTwo.ManuscriptChowCodim

/-!
# A nonzero pullback from a transverse system of coordinates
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

variable [Algebra F R] [Algebra.FiniteType F R] [IsDomain R]
variable [CharP F 2] [Infinite F] {a b : F}

theorem nonzero (m : Motion F R (Three a b)) (S : Paths F R) (hn : Normalization F R)
    (ha : a ≠ 0) (hb : b ≠ 0) (han : PurelyInsepQuadFormAniso a b)
    {z : R →ₐ[F] F} (hz : z ∈ S.points)
    (U V : Fin 4 → R) (h : quad a b U V = 0)
    (hu : ∀ i, m.translated z (U i) = universal a b i)
    (hv : m.translated z (V 0) = 1) :
    ∃ φ : CH3 F R →ₗ[ℤ] CH₀ F (Three a b), m.Pullback S φ ∧ φ ≠ 0 ∧
      ∃ (J : Ideal R) (hj : (codimThree F R).bound J),
        φ (cl F (codimThree F R) J hj) = originClass a b := by
  let := three_domain ha hb
  let I := Ideal.span (Set.range U)
  have he : m.pulled I z = RingHom.ker (origin a b) := by
    unfold Motion.pulled I
    rw [Ideal.map_span, ← Set.range_comp,
      show m.translated z ∘ U = universal a b from funext hu, ← origin_span]
  let J := localPart ((origin a b).comp (m.translated z)) I
  have hj : (codimThree F R).bound J :=
    m.cycle_bound hn (fun A _ _ _ => product_dim A ha hb) I he
  obtain ⟨φ,hφ⟩ := m.pullback S (fun A _ _ _ => product_le ha hb A)
  have hx : φ (cl F (codimThree F R) J hj) = originClass a b :=
    Motion.transverse hz (origin_finite a b) (Motion.local_image I he)
      (fun γ hγ => Motion.transverse_path (dimension_three ha hb) U V h he
        (by rw [hv,map_one]) hγ) (hφ J hj)
  refine ⟨φ,hφ,?_,J,hj,hx⟩
  intro h0
  exact origin_nonzero han (hx.symm.trans (by rw [h0]; rfl))

end
end PhaseTwo.ManuscriptChow
