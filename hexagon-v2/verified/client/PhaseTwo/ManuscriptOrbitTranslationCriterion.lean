import PhaseTwo.ManuscriptOrbitTranslationIdentity
import PhaseTwo.ManuscriptOrbitTranslationConductor
import PhaseTwo.ManuscriptOrbitTranslationNormality

/-!
# The group tangent and normality criteria in Corollary 8.9

The tangent condition identifies the two scheme fibers at the
identity. By Nakayama and equivariance the finite birational factor
is an isomorphism. The final assertion uses the true normalizations.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.PhaseTwo.AC CharTwo.Highest CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Toral _root_.PhaseTwo.DerivedCover
variable {F : Y.Flag} {w : F.P ≃ₗ[ℤ] F.P} {n : Y.Point K}
open CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Span

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {redY : Y.Reductive} {y : Null Y} {t : Y.Point R}
variable [Algebra.FiniteType K C] {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.ManuscriptTransfer
namespace Mark
variable (m : Mark red redY π x y F w)

theorem origin_projected (he : π.point (expPoint redY y).val = (expPoint red x).val)
    (a : Translation.ordinary red x) :
    origin redY y (projection red redY he a) = origin red x a := by
  obtain ⟨b,rfl⟩ := (fromOrbit red x).rangeRestrict_surjective a
  rw [show projection red redY he ((fromOrbit red x).rangeRestrict b) =
    (fromOrbit redY y).rangeRestrict (π.pull b) from
      Subtype.ext (projection_ambient red redY he b),origin_eval,origin_eval,π.counit]

include m

theorem tangent_criterion :
    Function.Surjective (birational red redY m.related m.isogeny) ↔
      vertical redY y π = tangent m.equations := by
  let i := birational red redY m.related m.isogeny
  let q := quotientIncl (fiber red π x).incl (Translation.ordinary redY y)
  have he : q.comp i = projection red redY m.related := factorization _ _ _ _
  constructor
  · intro h
    apply m.fiber_iff.mpr
    intro R _ _ t ht hk
    obtain ⟨p,rfl⟩ := OnClosure.iff.mp ht
    have hu := (projected_one m.related p).mpr hk
    rw [← he] at hu
    apply (m.quotient_one p).mp
    apply AlgHom.ext
    intro b
    obtain ⟨a,rfl⟩ := h b
    exact DFunLike.congr_fun hu a
  intro hl
  have hs {S : Type} [CommRing S] [Algebra K S] (p : Translation.ordinary redY y →ₐ[K] S)
      (hp : p.comp (q.comp i) = (sectionAtOne redY y S).comp (q.comp i)) :
      p.comp q = (sectionAtOne redY y S).comp q := by
    rw [he,projected_one] at hp
    apply (m.quotient_one p).mpr
    exact m.fiber_iff.mp hl _ (OnClosure.iff.mpr ⟨p,rfl⟩) hp
  obtain ⟨c,hc,h₁⟩ := fiber_conductor (i := i) (j := q)
    (birational_finite red redY m.related m.isogeny) m.ordinary.fppf (origin redY y) hs
  apply conductor_at_one red redY m.related m.isogeny c hc
  exact (origin_projected m.related c).symm.trans h₁

theorem normal_criterion :
    IsIntegrallyClosed (GroupCoord red x) ↔
      IsIntegrallyClosed (GroupCoord redY y) ∧ vertical redY y π = tangent m.equations := by
  rw [normality red redY m.related m.isogeny,m.tangent_criterion]

end Mark
end PhaseTwo.ManuscriptOrbit.Translation
