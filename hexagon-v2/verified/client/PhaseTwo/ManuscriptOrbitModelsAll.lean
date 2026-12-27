import PhaseTwo.ManuscriptOrbitModelsInvariants

/-!
# Corollary 9.1 at every involutive lift

The choice of chamber only occurs in the proof of the interval
calculation. All four étale charts and the tangent-cone comparison
use the same fixed subgroup and quotient for the indicated Weyl
involution, including when its Borel orbit is not open.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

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

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}
    {θ : (Hull.scheme (transverse (subtorus F.T hs))).Hom
      (Hull.scheme (transverse (subtorus F.T hs)))}

theorem fixed_invariant (red : G.Reductive) (d : F.Data)
    (h : Anti F w n hs) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hθ : (Hull.incl (transverse (subtorus F.T hs))).comp θ =
      (conjugate n).comp (Hull.incl (transverse (subtorus F.T hs))))
    (f : Factors (fixed θ) (inner (subtorus F.T hs)) θ) :
    let redN := central_reductive red d hs
    let redM := f.source redN
    ∀ b : Null G, IsConj (expPoint red b).val n →
      Invariant red hi b redM (p_w d w + r_w w) := by
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  obtain ⟨P,N,hP,hN,he,d',hsg,_,hp⟩ := chamber_signs red d hw
  let D := chamber F hP hN he
  have h' : Anti D w n hs := ⟨h.kernel,h.inverse,h.difference⟩
  intro redN redM b hc
  rw [← hp]
  exact adapted_invariant red d' h' hn hi hsg hθ f b hc

theorem cor_models (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
      let T := subtorus F.T hs
      let J := transverse T
      let N := Hull.scheme J
      let Q := quotientGroup (Hull.separating J) (inner_central T)
      Anti F w n hs ∧ N.Reductive ∧ IsLevi (Hull.incl J) ∧
      ∃ _ : Algebra.FiniteType K (N.rightInvariants (inner T).τ.range), Q.Reductive ∧
      ∃ θ : N.Hom N, (Hull.incl J).comp θ = (conjugate n).comp (Hull.incl J) ∧
      ∃ (f : Factors (fixed θ) (inner T) θ) (redM : (Hull.scheme (fixed θ)).Reductive),
        CentralIsogeny (f.map (Hull.separating J)) ∧
        ∀ b : Null G, IsConj (expPoint red b).val n →
          Ordinary (G := G) (involutionEval n hi) (coneEval b.val b.property) Q (p_w d w + r_w w) ∧
          Invariant red hi b redM (p_w d w + r_w w) := by
  obtain ⟨s,π,hs,h,redN,hJ,ft,redQ,hm,θ,hθ,f,redM,hf⟩ := group_models red d hn hi
  let := ft
  refine ⟨s,π,hs,h,redN,hJ,ft,redQ,θ,hθ,f,redM,hf,fun b hc => ?_⟩
  exact ⟨ordinary red redQ hi hc hm,fixed_invariant red d h hn hi hθ f b hc⟩

end PhaseTwo.ManuscriptOrbit.Models
