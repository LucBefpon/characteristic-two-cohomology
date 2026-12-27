import PhaseTwo.ToralCover
import PhaseTwo.ChartVertical

/-! # Compatibility with restriction of a chart to a closed subvariety -/

namespace PhaseTwo.Toral
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Rigidity CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {N : AffineGroup K B} {ι : Type}
variable {s : ℕ} {S : N.Torus s} {a : Frame S}
  {ψ : N.rightInvariants S.τ.range →ₐ[K] C} {b : N.Point R} {o : ι → R}


theorem down_immersion [Infinite K] (p : C →ₐ[K] R) (l₀ : Coordinates a ψ ι)
    (l : Coordinates a (p.comp ψ) ι) :
    (down p a ψ ι).comp l₀.immersion = l.immersion := by
  have he : Point.extend (down p a ψ ι) l₀.b = l.b := by
    apply coord_unique
    · rw [l.proj,← AlgHom.comp_assoc (down p a ψ ι),down_base,AlgHom.comp_assoc]
    intro i
    rw [l.torus,innerValue,innerValue,← AlgHom.comp_apply,down_embed,AlgHom.comp_apply,
      map_add (changeBase p ι s),map_one,change_X]
  have hx : down p a ψ ι ∘ Chart.outer a ψ = Chart.outer a (p.comp ψ) := by
    funext i
    rw [Function.comp_apply,Chart.outer,Chart.outer,← AlgHom.comp_apply,down_embed,
      AlgHom.comp_apply,change_X]
  rw [Coordinates.immersion,comp_parcel,he,hx]
  rfl

end
end PhaseTwo.Toral
