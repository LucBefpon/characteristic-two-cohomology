import SchemeMarkedProducts
import SchemeMarkedSpectrum
import PhaseTwo.EtaleNeighborhoodProducts

/-!
# The simultaneous completed products of Theorem C

The residual pair, the isogeny, the two strict rank drops and the dimension
of the affine factor are shared. The inputs are conventional closed primes
matched by the original ambient homeomorphism.
-/
namespace SchemeMarked
noncomputable section

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.TangentAndRees
open PhaseTwo.Interval PhaseTwo.Rep PhaseTwo.Orbit PhaseTwo.Residual PhaseTwo.Span
open PhaseTwo.Multiplicity PhaseTwo.Spectrum PhaseTwo.EtaleNeighborhood
open PhaseTwo.Manuscript.Local PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 1150000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

/-- Keep the actual étale presentation as well as the filtered formula.
For a specified presentation, chart_germ gives the inducing local map. -/
abbrev CompletedModel (x : R →ₐ[K] K) (z : S →ₐ[K] K) (n : ℕ) : Prop :=
  SchemeModelAt x (origin z n) ∧
  ∃ (F : Arrow (Germ.eval x) (Germ.eval (origin z n)))
    (E : Completed x ≃ₐ[K] MvPowerSeries (Fin n) (Completed z)),
    IsLocalHom F.f.toRingHom ∧ E = productIso F ∧
    ∀ (a b : Completed x) (t : ℕ),
      projectJet (Germ.eval x) t a = projectJet (Germ.eval x) t b ↔
        ∀ d : Fin n →₀ ℕ, ∀ r : ℕ, r + d.degree ≤ t →
        projectJet (Germ.eval z) r (MvPowerSeries.coeff d (E a)) =
        projectJet (Germ.eval z) r (MvPowerSeries.coeff d (E b))

theorem completed_model {x : R →ₐ[K] K} {z : S →ₐ[K] K} {n : ℕ}
    (h : SchemeModelAt x (origin z n)) : CompletedModel x z n := by
  obtain ⟨F, hF⟩ := model_arrow h
  exact ⟨h, F, productIso F, hF, rfl, product_filter F⟩

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CharP K 2] [IsAlgClosed K] {G : AffineGroup K A} {F : G.Flag}
    {red : G.Reductive} {x x₀ : Null G}
    {c : GroupCoord red x →ₐ[K] K} {l : Coord x.property →ₐ[K] K}

/-- M gives the invariant models and Q (the manuscript's M') the ordinary
models. The normalized group mark k is retained, in addition to c and l. -/
abbrev ResidualProducts (d : F.Data) (x₀ : Null G) (c : GroupCoord red x →ₐ[K] K)
    (l : Coord x.property →ₐ[K] K) : Prop :=
  ∃ (B C : Type) (_ : CommRing B) (_ : CommRing C) (_ : Algebra K B) (_ : Algebra K C)
    (_ : Algebra.FiniteType K B) (_ : Algebra.FiniteType K C)
    (M : AffineGroup K B) (Q : AffineGroup K C) (redM : M.Reductive) (redQ : Q.Reductive)
    (D : M.Flag) (dM : D.Data) (V : Q.Flag) (dQ : V.Data)
    (α : M.Hom Q) (zM : Null M) (z : Null Q)
    (n : G.Point K) (w : F.P ≃ₗ[ℤ] F.P) (k : GroupCoord red x →ₐ[K] K),
    IsConj (expPoint red x₀).val n ∧ OpenAt F n ∧ F.Implements n w.toLinearMap ∧
    k.comp (groupRestrict red x) = n.eval ∧
    CentralIsogeny α ∧ ssRank dM < ssRank d ∧ ssRank dQ < ssRank d ∧
    (expPoint redQ z).val = α.point (expPoint redM zM).val ∧
    let r := p_w d w + r_w w
    CompletedModel k (groupOne redQ z) r ∧
    CompletedModel c (groupOne redQ z) r ∧
    CompletedModel l (lieOrigin redQ z) r ∧
    CompletedModel (groupMark k) (groupMark (groupOne redM zM)) r ∧
    CompletedModel (groupMark c) (groupMark (groupOne redM zM)) r ∧
    CompletedModel (lieMark red (x := x) l)
      (lieMark redM (x := zM) (lieOrigin redM zM)) r

theorem residual_products (d : F.Data) (h : SchemeProducts d x₀ c l) :
    ResidualProducts d x₀ c l := by
  obtain ⟨n, _, w, _, hn, ho, hw, _, _, _, _, _, hs, _, k, hk, _, f, _,
    D, dM, _, _, _, _, dQ, _, _, _, _, _, _, _, _, z, _, hz,
    hnk, hr, hg, hl, hi, hrM, zM, hm, hki, hci, hli⟩ := h
  let redN := central_reductive red d hs
  let redM := f.source redN
  let := f.target_finite redN
  let redQ := f.target redN
  refine ⟨_, _, _, _, _, _, _, _, _, _, redM, redQ, D, dM, _, dQ, _, zM, z, n, w, k,
    hn, ho, hw, hk, hi, hrM, hr, ?_, completed_model hnk, completed_model hg,
    completed_model hl, completed_model hki, completed_model hci, completed_model hli⟩
  rw [hm]
  exact hz

/-- No flag, nilpotent label of the marked orbit, or local model is an input. -/
theorem theoremC_completed_products (red : G.Reductive) (x : Null G)
    (P : PrimeSpectrum (GroupCoord red x)) (Q : PrimeSpectrum (Coord x.property))
    (hc : IsClosed ({P} : Set (PrimeSpectrum (GroupCoord red x))))
    (hp : psiSpec red (PhaseTwo.splitting red) (PrimeSpectrum.comap (groupRes red x).toRingHom P) =
      PrimeSpectrum.comap (quotient x.property).toRingHom Q)
    (hv : P ≠ primeOf (groupOne red x)) :
    ∃ (c : GroupCoord red x →ₐ[K] K) (l : Coord x.property →ₐ[K] K) (x₀ : Null G),
      primeOf c = P ∧ primeOf l = Q ∧
      c.comp (groupRestrict red x) = (expPoint red x₀).val.eval ∧
      l.comp (lieRestrict x) = G.model.atVector x₀.val ∧
      ∃ (F : G.Flag) (d : F.Data), ResidualProducts d x₀ c l := by
  obtain ⟨c, l, x₀, rfl, rfl, h₀, hl⟩ := recover_marks red x P Q hc hp
  have he : (expPoint red x₀).val ≠ 1 := by
    intro h
    exact hv (congrArg primeOf (PhaseTwo.Slice.vertex_marks h₀ hl h).1)
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  exact ⟨c, l, x₀, rfl, rfl, h₀, hl, F, d, residual_products d (scheme_products d h₀ hl he)⟩

end
end SchemeMarked

#print axioms SchemeMarked.completed_model
#print axioms SchemeMarked.residual_products
#print axioms SchemeMarked.theoremC_completed_products
