import PhaseTwo.ToralParcel

/-! # Injectivity and compatibility with the marked points -/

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


variable {l : Coordinates a ψ ι}
    {f : Piece a ψ ι →ₐ[K] Localization.Away (discValue a b)}

theorem FiberImage.maps_onto (h : FiberImage ψ b o)
    (hf : f.comp l.immersion = (loc K (discValue a b)).comp (parcel b o o))
    (v : Piece a ψ ι →ₐ[K] K) :
    ∃ u : Localization.Away (discValue a b) →ₐ[K] K, u.comp f = v := by
  have he : (Point.extend v l.b).eval.comp (N.rightInvariants S.τ.range).val =
      (v.comp (baseMap a ψ ι)).comp ψ := by
    rw [AlgHom.comp_assoc,← l.proj]
    rfl
  obtain ⟨p,hp,hx⟩ := h.lifts _ (v ∘ Chart.outer a ψ) _ he
  have hu : IsUnit (p (discValue a b)) := by
    change IsUnit ((Point.extend p b).eval a.disc.val)
    rw [hp]
    have h' := (immersion_disc l).map v
    rw [l.constant] at h'
    exact h'
  refine ⟨awayLiftAlgHom p hu,immersion_ext l h.surj ?_⟩
  rw [AlgHom.comp_assoc,hf,← AlgHom.comp_assoc,loc_eval,comp_parcel,hp,hx,
    Coordinates.immersion,comp_parcel]

theorem FiberImage.injective [IsAlgClosed K] [IsReduced C] [Algebra.FiniteType K C] [Finite ι]
    (h : FiberImage ψ b o)
    (hf : f.comp l.immersion = (loc K (discValue a b)).comp (parcel b o o)) :
    Function.Injective f := by
  let := piece_reduced a ψ (ι := ι)
  let := piece_type a ψ (ι := ι)
  intro x y hxy
  apply sub_eq_zero.mp
  apply Chart.detects (K := K)
  intro v
  obtain ⟨p,rfl⟩ := h.maps_onto hf v
  rw [AlgHom.comp_apply,map_sub,hxy,sub_self,map_zero]

theorem compare_point [Infinite K] (hψ : Function.Surjective ψ)
    (hf : f.comp l.immersion = (loc K (discValue a b)).comp (parcel b o o))
    {p : C →ₐ[K] K} (hp : p.comp ψ = N.ε.comp (N.rightInvariants S.τ.range).val)
    (g : R →ₐ[K] K) (h₁ : Point.extend g b = 1) (h₂ : g ∘ o = 0)
    (hu : IsUnit (g (discValue a b))) : (awayLiftAlgHom g hu).comp f = mark hp a ι := by
  apply immersion_ext l hψ
  rw [AlgHom.comp_assoc,hf,← AlgHom.comp_assoc,loc_eval,comp_parcel,h₁,h₂,l.center_at hp]
  rfl

end
end PhaseTwo.Toral
