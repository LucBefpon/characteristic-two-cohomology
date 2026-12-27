import PhaseTwo.ToralOrigin
import PhaseTwo.ToralSquares

/-! # The pointed radicial map to the local chart -/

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
variable {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P} {s r : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {ρ : F.P →ₗ[ℤ] CharTwo.Lattice r} {U : N.Torus F.rank} {S : N.Torus s} {θ : N.Hom N}
    {c : CocharacterForm F w π ρ}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    {sep : N.separating} {fac : Factors (fixed θ) S θ}
    [Algebra.FiniteType K (N.rightInvariants S.τ.range)]
    {redQ : (quotientGroup sep fac.central).Reductive} {z : Null (quotientGroup sep fac.central)}
    {redM : (Hull.scheme (fixed θ)).Reductive} {zM : Null (Hull.scheme (fixed θ))}
open OpenProduct
variable [Finite ι] {a : Frame S}


theorem comparison (redN : N.Reductive) {n : G.Point K} {hs : Function.Surjective π}
    {hρ : Function.Surjective ρ} (h : Anti F w n hs) (p : Plus F w n hρ)
    (c : CocharacterForm F w π ρ) (tp : TorusPosition F w π U S θ)
    (he : (expPoint redQ z).val = (fac.map sep).point (expPoint redM zM).val)
    (l : Coordinates a (groupProjection redQ z) ι) :
    let b := c.chartValue U θ (groupProjection redM zM) ι
    let o := OpenProduct.outer K ι (a_w w) (s-a_w w) (GroupCoord redM zM)
    let d := discValue a b
    let k := specialize (groupOne redM zM) (0 : ι → K)
      (1 : Fin (a_w w) → Kˣ) (1 : Fin (s-a_w w) → Kˣ)
    let hd : IsUnit (k d) := by
      change IsUnit (specialize _ _ _ _ (discValue _ _))
      rw [disc_origin]; exact isUnit_one
    ∃ f : Piece a (groupProjection redQ z) ι →ₐ[K] Localization.Away d,
      Function.Injective f ∧ Local.Squares f.toRingHom ∧
      f.comp l.immersion = (loc K d).comp (parcel b o o) ∧
      (awayLiftAlgHom k hd).comp f = mark (quotient_origin (fac := fac) redQ z) a ι := by
  intro b o d k hd
  let := group_domain redM zM
  let := group_finite redM zM
  let := group_domain redQ z
  let := group_finite redQ z
  let := OpenProduct.domain ι (a_w w) (s-a_w w) (GroupCoord redM zM)
  let := OpenProduct.finite_type K ι (a_w w) (s-a_w w) (GroupCoord redM zM)
  have hx := chart_image c tp he ι
  obtain ⟨f,hf⟩ := hx.lift l
  obtain ⟨d'⟩ := factor_units redN tp h p fac c
  have hs' := d'.substitution_squares sep tp ι (groupProjection_surj redM zM)
  refine ⟨f,hx.injective hf,compare_squares hf hs',hf,?_⟩
  exact compare_point hx.surj hf (quotient_origin (fac := fac) redQ z) k (chart_origin c U ι redM zM)
    (funext (specialize_outer _ _ _ _)) hd

end
end PhaseTwo.Toral
