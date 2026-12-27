import MarkBridgeRepresentative
import SchemeMarkedResidual

/-!
# Projection to the previously checked completed products

Use the data of the given arrows. No model_arrow choice is made here.
-/
namespace MarkBridge
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration
open PhaseTwo.Rep PhaseTwo.Orbit PhaseTwo.Residual PhaseTwo.Span
open PhaseTwo.Multiplicity PhaseTwo.Spectrum
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {K A R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {p : R →ₐ[K] K} {q : S →ₐ[K] K} {r : ℕ} {a : R} {d : MvPolynomial (Fin r) S}
    {v : Localization.Away d →ₐ[K] K} {F : Localization.Away a →ₐ[K] Localization.Away d}

theorem Induced.completedModel (L : Induced p (origin q r) v F) :
    CompletedModel p q r :=
  ⟨L.model, L.arrow, productIso L.arrow, L.localHom, rfl, product_filter L.arrow⟩

variable [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {red : G.Reductive} {x x₀ : Null G} {D : G.Flag} {δ : D.Data}
    {c : GroupCoord red x →ₐ[K] K} {l : Coord x.property →ₐ[K] K}
    {n : G.Point K} {w : D.P ≃ₗ[ℤ] D.P}

/-- Inside this single elimination the central isogeny, both strict rank
drops, six local arrows and six filtered series equivalences are retained. -/
theorem AtRepresentative.residualProducts (h : AtRepresentative δ x₀ c l n w) (hne : n ≠ 1) :
    ResidualProducts δ x₀ c l := by
  obtain ⟨hn, ho, hw, _, k, _, _, hk, _, _, _, _, _, hs, _, _, f, _, E, dM, _, _,
    _, _, dQ, _, _, _, _, _, _, _, _, z, zM, _, hz, hm, ht, N, L, _, _⟩ := h
  let redN := central_reductive red δ hs
  let := f.target_finite redN
  refine ⟨_, _, _, _, _, _, _, _, _, _, f.source redN, f.target redN, E, dM, _, dQ, _,
    zM, z, n, w, k, hn, ho, hw, hk, f.central_isogeny redN, (ht hne).1, (ht hne).2, ?_,
    N.involutions.closed.completedModel, L.involutions.closed.completedModel,
    L.nullcone.closed.completedModel, N.tate.closed.completedModel, L.tate.closed.completedModel,
    L.ext.closed.completedModel⟩
  rw [hm]
  exact hz

end
end MarkBridge

#print axioms MarkBridge.Induced.completedModel
#print axioms MarkBridge.AtRepresentative.residualProducts
