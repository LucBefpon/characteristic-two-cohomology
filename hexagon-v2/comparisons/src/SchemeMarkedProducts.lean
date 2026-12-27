import SchemeMarkedCharts
import PhaseTwo.ManuscriptEarlyLocalTruncation

/-!
# The filtration in a completed product chart

Agreement modulo the (t+1)-st power of the actual maximal ideal is
equivalent to coefficientwise agreement to order t minus the monomial degree.
The residual coefficient ring is itself the completion of a local ring.
-/
namespace SchemeMarked
noncomputable section

open PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.Manuscript.Local PhaseTwo.EtaleNeighborhood
open IsLocalRing

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {x : R →ₐ[K] K} {z : S →ₐ[K] K} {n : ℕ}

theorem arrow_filter (F : Arrow x z) (a b : completion x) (t : ℕ) :
    projectJet z t (Formal.iso F a) = projectJet z t (Formal.iso F b) ↔
      projectJet x t a = projectJet x t b := by
  change Formal.jets F.point t (projectJet x t a) =
    Formal.jets F.point t (projectJet x t b) ↔ _
  obtain ⟨p, hp⟩ := jet_surj x t (projectJet x t a)
  obtain ⟨q, hq⟩ := jet_surj x t (projectJet x t b)
  rw [← hp, ← hq, Formal.jets_apply, Formal.jets_apply, jet_eq, jet_eq,
    ← map_sub, F.jet.power_iff, F.point]

theorem series_filter (a b : completion (origin z n)) (t : ℕ) :
    projectJet (origin z n) t a = projectJet (origin z n) t b ↔
      ∀ d : Fin n →₀ ℕ, ∀ r : ℕ, r + d.degree ≤ t →
      projectJet z r (MvPowerSeries.coeff d (Formal.seriesIso z n a)) =
      projectJet z r (MvPowerSeries.coeff d (Formal.seriesIso z n b)) := by
  have ha := Formal.reprAt_jet a t
  have hb := Formal.reprAt_jet b t
  change a.val t = b.val t ↔
    ∀ d : Fin n →₀ ℕ, ∀ r : ℕ, r + d.degree ≤ t →
      projectJet z r (MvPowerSeries.coeff d (Formal.expand a)) =
      projectJet z r (MvPowerSeries.coeff d (Formal.expand b))
  constructor
  · intro h d r hr
    rw [Formal.expand_coeff (ha.trans h) d r hr, Formal.expand_coeff ha d r hr]
  · intro h
    rw [← ha, ← hb]
    apply Formal.jet_ext_coeff
    intro d r hr
    rw [← Formal.expand_coeff ha d r hr.le, ← Formal.expand_coeff hb d r hr.le]
    exact h d r hr.le

def powerCoeffs (n : ℕ) (e : R ≃ₐ[K] S) :
    MvPowerSeries (Fin n) R ≃ₐ[K] MvPowerSeries (Fin n) S :=
  AlgEquiv.ofAlgHom (MvPowerSeries.mapAlgHom e.toAlgHom)
    (MvPowerSeries.mapAlgHom e.symm.toAlgHom)
    (by
      apply AlgHom.ext
      intro a
      apply MvPowerSeries.ext
      intro d
      exact e.apply_symm_apply (MvPowerSeries.coeff d a))
    (by
      apply AlgHom.ext
      intro a
      apply MvPowerSeries.ext
      intro d
      exact e.symm_apply_apply (MvPowerSeries.coeff d a))

theorem coeff_powerCoeffs (n : ℕ) (e : R ≃ₐ[K] S) (a : MvPowerSeries (Fin n) R)
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (powerCoeffs n e a) = e (MvPowerSeries.coeff d a) := rfl

abbrev Completed (x : R →ₐ[K] K) := ↥(completion (Germ.eval x))

/-- On completions of the two local rings, including the residual one. -/
def productIso (F : Arrow (Germ.eval x) (Germ.eval (origin z n))) :
    Completed x ≃ₐ[K] MvPowerSeries (Fin n) (Completed z) :=
  (((Formal.iso F).trans (Formal.localIso (origin z n)).symm).trans
    (Formal.seriesIso z n)).trans (powerCoeffs n (Formal.localIso z))

theorem product_filter (F : Arrow (Germ.eval x) (Germ.eval (origin z n)))
    (a b : Completed x) (t : ℕ) :
    projectJet (Germ.eval x) t a = projectJet (Germ.eval x) t b ↔
      ∀ d : Fin n →₀ ℕ, ∀ r : ℕ, r + d.degree ≤ t →
      projectJet (Germ.eval z) r (MvPowerSeries.coeff d (productIso F a)) =
      projectJet (Germ.eval z) r (MvPowerSeries.coeff d (productIso F b)) := by
  let w := origin z n
  let u := (Formal.localIso w).symm (Formal.iso F a)
  let v := (Formal.localIso w).symm (Formal.iso F b)
  have h : projectJet w t u = projectJet w t v ↔
      projectJet (Germ.eval x) t a = projectJet (Germ.eval x) t b := by
    rw [← arrow_filter (Formal.localArrow w)]
    change projectJet _ _ (Formal.localIso w u) = projectJet _ _ (Formal.localIso w v) ↔ _
    rw [show Formal.localIso w u = _ from (Formal.localIso w).apply_symm_apply (Formal.iso F a),
        show Formal.localIso w v = _ from (Formal.localIso w).apply_symm_apply (Formal.iso F b)]
    exact arrow_filter F a b t
  rw [← h, series_filter]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  exact (arrow_filter (Formal.localArrow z)
    (MvPowerSeries.coeff d (Formal.seriesIso z n u))
    (MvPowerSeries.coeff d (Formal.seriesIso z n v)) r).symm

def productAdic (F : Arrow (Germ.eval x) (Germ.eval (origin z n))) :
    AtCompletion x ≃ₗ[K] MvPowerSeries (Fin n) (Completed z) :=
  (localAdic x).trans (productIso F).toLinearEquiv

theorem productAdic_mul (F : Arrow (Germ.eval x) (Germ.eval (origin z n)))
    (a b c : AtCompletion x) :
    (∀ t, coordinate _ t a * coordinate _ t b = coordinate _ t c) ↔
      productAdic F a * productAdic F b = productAdic F c := by
  rw [localAdic_mul x]
  exact ((productIso F).injective.eq_iff (a := localAdic x a * localAdic x b)
    (b := localAdic x c)).symm.trans (by rw [map_mul (productIso F)]; rfl)

theorem productAdic_filter (F : Arrow (Germ.eval x) (Germ.eval (origin z n)))
    (a b : AtCompletion x) (t : ℕ) :
    coordinate _ (t+1) a = coordinate _ (t+1) b ↔
      ∀ d : Fin n →₀ ℕ, ∀ r : ℕ, r + d.degree ≤ t →
      projectJet (Germ.eval z) r (MvPowerSeries.coeff d (productAdic F a)) =
      projectJet (Germ.eval z) r (MvPowerSeries.coeff d (productAdic F b)) := by
  rw [← (stageJet (eval_ker x) t).injective.eq_iff]
  exact product_filter F (localAdic x a) (localAdic x b) t

end
end SchemeMarked

#print axioms SchemeMarked.arrow_filter
#print axioms SchemeMarked.series_filter
#print axioms SchemeMarked.productIso
#print axioms SchemeMarked.product_filter
#print axioms SchemeMarked.productAdic_mul
#print axioms SchemeMarked.productAdic_filter
