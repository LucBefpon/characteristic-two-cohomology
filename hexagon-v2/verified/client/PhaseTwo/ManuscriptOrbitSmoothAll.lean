import PhaseTwo.ManuscriptOrbitSmoothLocal

/-!
# Corollary 9.5

The two lattice tests characterize smoothness on principal open
neighbourhoods of the paired points and their two spectral images.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity


theorem cor_smooth (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n ^ 2 = 1)
    (hc : IsConj (expPoint red b).val n) :
    (SmoothNear (involutionEval n hi) ↔ VarietySmoothCriterion d w) ∧
    (SmoothNear (coneEval b.val b.property) ↔ VarietySmoothCriterion d w) ∧
    (SmoothNear (tateMark n hi) ↔ SpectrumSmoothCriterion d w) ∧
    (SmoothNear (extMark red b) ↔ SpectrumSmoothCriterion d w) := by
  obtain ⟨s,π,hs,h,redN,_,ft,redQ,θ,hθ,f,redM,_,hall⟩ := cor_models red d hn hi
  let := ft
  obtain ⟨ho,hInv⟩ := hall b hc
  obtain ⟨D,dM,ρ,hρ,p,q,dQ,j,pr,_⟩ := h.bases red d hn hi hθ f
  obtain ⟨hdM,hdQ⟩ := dimension_at red d h hn hi hθ f dM dQ
  obtain ⟨ci,cl⟩ := cone_transfer red d dQ hi ho hdQ
  obtain ⟨ct,ce⟩ := invariant_transfer red d redM dM hi hInv hdM
  obtain ⟨rank,_⟩ := root_structure K G red F d
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  have hv := (cone_vertex redQ dQ).trans (variety_criterion h hw.involutive rank.support.signed pr).symm
  have hx := (ext_vertex redM dM).trans (spectrum_criterion p q).symm
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let := G.T_finiteType
  let := ext_finite red
  obtain ⟨_,_⟩ := paired_domains red
  let := (evalExt_injective red).isDomain (evalExt red)
  let := (evalT_injective red).isDomain G.evalT
  exact ⟨(smooth_iff _).trans (ci.trans hv),(smooth_iff _).trans (cl.trans hv),
    (smooth_iff _).trans (ct.trans hx),(smooth_iff _).trans (ce.trans hx)⟩

end PhaseTwo.ManuscriptOrbit.Smooth
