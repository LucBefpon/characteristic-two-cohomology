import PhaseTwo.ToralImage
import PhaseTwo.ChartImmersion

/-! # Comparison on a central quotient chart using rational points -/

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


structure FiberImage (ψ : N.rightInvariants S.τ.range →ₐ[K] C) (b : N.Point R)
    (o : ι → R) : Prop where
  surj : Function.Surjective ψ
  lands : ∀ p : R →ₐ[K] K, ∃ q : C →ₐ[K] K,
    (Point.extend p b).eval.comp (N.rightInvariants S.τ.range).val = q.comp ψ
  lifts : ∀ (y : N.Point K) (x : ι → K) (q : C →ₐ[K] K),
    y.eval.comp (N.rightInvariants S.τ.range).val = q.comp ψ →
    ∃ p : R →ₐ[K] K, Point.extend p b = y ∧ p ∘ o = x

theorem immersion_ext (l : Coordinates a ψ ι) (h : Function.Surjective ψ)
    {f g : Piece a ψ ι →ₐ[K] R} (he : f.comp l.immersion = g.comp l.immersion) : f = g := by
  apply AlgHom.ext
  intro x
  obtain ⟨y,k,hx⟩ := (l.covers h).2 x
  have hu := (((l.covers h).1).pow k).map f
  apply hu.mul_right_cancel
  rw [← map_pow,← map_mul,hx,show f (l.immersion _) = g (l.immersion _) from
    DFunLike.congr_fun he y,show f (l.immersion _) = g (l.immersion _) from DFunLike.congr_fun he _,
    ← map_mul,hx]

def discValue (a : Frame S) (b : N.Point R) := b.eval a.disc.val

theorem immersion_disc (l : Coordinates a ψ ι) :
    IsUnit (l.immersion (MvPolynomial.C a.disc.val)) := by
  rw [l.pulled]
  exact (all_units a ψ ι).1

theorem parcel_disc (a : Frame S) (b : N.Point R) (o : ι → R) :
    parcel b o o (MvPolynomial.C a.disc.val) = discValue a b := poly_C _ _ _

theorem parcel_unit (a : Frame S) (b : N.Point R) (o : ι → R) (h : IsUnit (discValue a b)) :
    IsUnit (parcel b o o (Coordinates.denominator a ι)) := by
  rw [Coordinates.denominator,parcel,poly_C,map_mul,map_prod,IsUnit.mul_iff,IsUnit.prod_iff]
  exact ⟨h,fun i _ => a.positive_unit (p := b.eval.comp (N.rightInvariants S.τ.range).val)
    h b rfl i⟩

theorem FiberImage.lift [IsAlgClosed K] [Algebra.FiniteType K R] [IsReduced R]
    (h : FiberImage ψ b o) (l : Coordinates a ψ ι) :
    ∃ f : Piece a ψ ι →ₐ[K] Localization.Away (discValue a b),
      f.comp l.immersion = (loc K (discValue a b)).comp (parcel b o o) := by
  let r := loc K (discValue a b)
  let z := Point.extend r b
  have hv : ∀ c, ψ c = 0 → b.eval c.val = 0 := by
    intro c hc
    apply Chart.detects (K := K)
    intro p
    obtain ⟨q,hq⟩ := h.lands p
    exact (DFunLike.congr_fun hq c).trans (by rw [AlgHom.comp_apply,hc,map_zero])
  let w := AlgHom.liftOfSurjective ψ h.surj (b.eval.comp (N.rightInvariants S.τ.range).val) hv
  have he : w.comp ψ = b.eval.comp (N.rightInvariants S.τ.range).val :=
    AlgHom.liftOfSurjective_comp _ _ _ _
  have hu : IsUnit (discValue a z) := loc_unit K (discValue a b)
  obtain ⟨f,hf,_⟩ := l.lift z (r ∘ o) (r.comp w) (by
    rw [AlgHom.comp_assoc,he]
    rfl) (parcel_unit a z _ hu)
  exact ⟨f,hf.trans (comp_parcel r b o o).symm⟩

end
end PhaseTwo.Toral
