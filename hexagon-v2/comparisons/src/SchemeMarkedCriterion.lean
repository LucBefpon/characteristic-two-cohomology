import SchemeMarkedOpen
import SchemeMarkedProducts
import PhaseTwo.EtaleNeighborhoodComparison

/-!
# An étale model on one basic neighborhood, pointed in the ordinary spectrum

The open on the source alone is sufficient. The criterion takes no
lifting hypothesis at any other chart, chosen character of the localized
ring, or a priori isomorphism of completions.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.OrbitOpen CharTwo.ExtensionA204.IntegrationDischarge
open PhaseTwo.Chart PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open PhaseTwo.Manuscript.Local PhaseTwo.OrbitFieldGradedLocal

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]
    {x : R →ₐ[K] K} {y : S →ₐ[K] K} {a : R} {d : S}

/-- The morphism out of the source open, viewed on its prime spectrum. -/
def fromOpen (φ : R →ₐ[K] Localization.Away d) :
    ↥(PrimeSpectrum.basicOpen d) → PrimeSpectrum R :=
  PrimeSpectrum.comap φ.toRingHom ∘ (SchemeMarked.principal d).symm

theorem fromOpen_mark_iff (φ : R →ₐ[K] Localization.Away d)
    {v : Localization.Away d →ₐ[K] K} (hv : v.comp (loc K d) = y)
    (p : ↥(PrimeSpectrum.basicOpen d)) (hp : p.val = primeOf y) :
    fromOpen φ p = primeOf x ↔ v.comp φ = x := by
  have he : SchemeMarked.principal d (primeOf v) = p := by
    apply Subtype.ext
    exact (congrArg primeOf hv).trans hp.symm
  rw [← he, fromOpen, Function.comp_apply, Homeomorph.symm_apply_apply]
  change primeOf (v.comp φ) = primeOf x ↔ _
  exact (primeOf_injective (K := K) (R := R)).eq_iff

variable [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]

/-- The right hand side is finite presentation and the usual relative
square-zero test on a single principal open through the actual source prime.
The reverse direction uses the release's shrinking theorem. -/
theorem one_open_iff [CharP K 2] (x : R →ₐ[K] K) (y : S →ₐ[K] K) :
    SchemeModelAt x y ↔
      ∃ (d : S) (φ : R →ₐ[K] Localization.Away d) (p : ↥(PrimeSpectrum.basicOpen d)),
        p.val = primeOf y ∧ fromOpen φ p = primeOf x ∧
        (letI := φ.toRingHom.toAlgebra
         Algebra.FinitePresentation R (Localization.Away d) ∧
         ∀ ⦃D : Type⦄ [CommRing D] [Algebra R D] (I : Ideal D), I ^ 2 = ⊥ →
           Function.Bijective ((Ideal.Quotient.mkₐ R I).comp :
             (Localization.Away d →ₐ[R] D) → Localization.Away d →ₐ[R] D ⧸ I)) := by
  constructor
  · intro h
    obtain ⟨d, v, φ, hv, hφ, hc⟩ := h.etale
    have hd : y d ≠ 0 := by
      rw [← hv]
      exact ((loc_unit K d).map v).ne_zero
    exact ⟨d, φ, openMark y hd, rfl, (fromOpen_mark_iff φ hv _ rfl).mpr hφ,
      certificate_iff.mp hc⟩
  · rintro ⟨d, φ, p, hp, hφ, hc⟩
    have hd : y d ≠ 0 := by
      have hm : primeOf y ∈ PrimeSpectrum.basicOpen d := hp ▸ p.property
      exact (PrimeSpectrum.mem_basicOpen _ _).mp hm
    let v := awayLiftAlgHom y (isUnit_iff_ne_zero.mpr hd)
    have hv : v.comp (loc K d) = y := loc_eval _
    exact scheme_model ⟨d, v, φ, hv, (fromOpen_mark_iff φ hv p hp).mp hφ,
      certificate_iff.mpr hc⟩

/-- Record the local-ring square, the marked open cover, and the isomorphism
of completions induced by that very map, simultaneously for the same witness. -/
theorem realized_neighborhood (h : SchemeModelAt x y) :
    ∃ (a : R) (d : S) (v : Localization.Away d →ₐ[K] K)
      (g : Localization.Away a →ₐ[K] Localization.Away d)
      (ha : x a ≠ 0) (hd : y d ≠ 0)
      (hy : v.comp (loc K d) = y) (hx : (v.comp g).comp (loc K a) = x),
      Certificate g ∧ Fppf g.toRingHom ∧
      Continuous (chartSpec g) ∧ IsOpenMap (chartSpec g) ∧
      Function.Surjective (chartSpec g) ∧ chartSpec g (openMark y hd) = openMark x ha ∧
      ∃ (F : Stalk x →ₐ[K] Stalk y) (E : Completed x ≃ₐ[K] Completed y),
        IsLocalHom F.toRingHom ∧ (Germ.eval y).comp F = Germ.eval x ∧
        (Germ.germMap g (q := v) rfl).comp (openStalk ha hx).toAlgHom =
          (openStalk hd hy).toAlgHom.comp F ∧
        (∀ b, E (complete (Germ.eval x) b) = complete (Germ.eval y) (F b)) ∧
        (∀ t b c, projectJet (Germ.eval y) t (E b) = projectJet (Germ.eval y) t (E c) ↔
          projectJet (Germ.eval x) t b = projectJet (Germ.eval x) t c) := by
  obtain ⟨a, d, v, g, ha, hd, hy, hx, hc, hf, _⟩ := h
  obtain ⟨hct, ho, hs⟩ := chartSpec_open hc hf
  obtain ⟨F, hF, he, _⟩ := chart_germ ha hd hy hx hc
  exact ⟨a, d, v, g, ha, hd, hy, hx, hc, hf, hct, ho, hs, chartSpec_mark ha hd hy hx,
    F.f, Formal.iso F, hF, F.point, chart_stalk_square ha hd hy hx F.f he,
    Formal.pull_complete F.point, fun t b c => arrow_filter F b c t⟩

end
end SchemeMarked

#print axioms SchemeMarked.fromOpen_mark_iff
#print axioms SchemeMarked.one_open_iff
#print axioms SchemeMarked.realized_neighborhood
