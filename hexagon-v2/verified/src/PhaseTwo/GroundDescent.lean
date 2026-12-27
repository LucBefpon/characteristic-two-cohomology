import PhaseTwo.GroundStep
import PhaseTwo.GroundScalar
import PhaseTwo.GroundDefect
import CharTwo.GeoBase

/-!
# Descent of the integration isomorphism

The isomorphism need only be given over an algebraically closed
extension. Its value and first derivative at zero are rational.
Successive homogeneous errors are killed by stabilizer rigidity,
so the map descends even along inseparable field extensions.
-/
namespace PhaseTwo.Ground
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {red : G.Reductive} {φ : (G.extendField L).Involutions ≃ₐ[L] (G.extendField L).Cone}

theorem initial_rational (hφ : Realizes (red.extendField L) φ)
    (q : ℕ) (hq : q < 2) (b : G.Involutions) :
    ∃ c : G.Cone, coneProj (G.extendField L) q (φ (G.scalarI L b)) =
      G.scalarCone L red.smooth c := by
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  rw [G.scalarI_restrict]
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · refine ⟨algebraMap K G.Cone (G.ε a),?_⟩
    rw [(jet_terms hφ _).1]
    let := (Geometric.reductions (R := L) red).1
    rw [(G.scalarCone_extends L red.smooth).scalar]
    exact congrArg (algebraMap L (G.extendField L).Cone) (G.extendField_ε L a)
  exact ⟨G.polyD.restrict (G.linearJet a),by
    rw [(jet_terms hφ _).2,G.scalarCone_restrict,G.scalarQ_linear]⟩

section Reduced
variable [IsReduced (L ⊗[K] G.Involutions)] [IsReduced (L ⊗[K] G.Cone)]
    (u : L →ₗ[K] K) (hu : u 1 = 1)

include hu in
theorem integration_error_zero (hφ : Realizes (red.extendField L) φ)
    (he : ((G.extendField L).involutionAction (red.extendField L).smooth).Equivariant
      ((G.extendField L).coneAction (red.extendField L).smooth) φ.toAlgHom) :
    ∀ b, error (G.scalarI_extends L) (G.scalarCone_extends L red.smooth) u φ b = 0 := by
  let hi := G.scalarI_extends L
  let hj := G.scalarCone_extends L red.smooth
  refine zero_error hφ (error hi hj u φ) ?_ ?_ ?_
  · exact error_act hi hj u φ (G.involutionAction red.smooth) _ (G.coneAction red.smooth) _
      (group_action L red.smooth) (cone_action L red.smooth) he
  · intro q hq
    exact error_rational hi hj u hu φ _ (part_projection L red.smooth q u)
      (initial_rational (red := red) hφ q hq)
  intro m hm hb
  exact error_product hi hj u hu φ _ (part_projection L red.smooth m u)
    (projected_square hm hb)
end Reduced

theorem integration_descent (hφ : Realizes (red.extendField L) φ)
    (he : ((G.extendField L).involutionAction (red.extendField L).smooth).Equivariant
      ((G.extendField L).coneAction (red.extendField L).smooth) φ.toAlgHom) :
    ∃ ψ : G.Involutions ≃ₐ[K] G.Cone,
      RationalIso (G.involutionAction red.smooth) (G.coneAction red.smooth) ψ ∧
      ∀ a, G.scalarCone L red.smooth (ψ a) = φ (G.scalarI L a) := by
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  obtain ⟨ψ,hψ⟩ := error_descend (G.scalarI_extends L) (G.scalarCone_extends L red.smooth)
    u φ (integration_error_zero (red := red) u hu hφ he)
  exact ⟨ψ,rationalIso_of_equivariant
    (descend_equivariant (G.scalarI_extends L) (G.scalarCone_extends L red.smooth) φ
      _ _ _ _ (group_action L red.smooth) (cone_action L red.smooth) he hψ),hψ⟩

end
end PhaseTwo.Ground
