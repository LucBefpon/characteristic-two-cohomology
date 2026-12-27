import SchemeMarkedAdic
import PhaseTwo.EtaleNeighborhoodModel

/-!
# The map on local rings and completions from an étale chart

We use the very map between the two principal opens of the chart.
It induces a unique local map of germs and hence the displayed comparison
of the two maximal-ideal completions, on representatives in every quotient.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.ExtensionA204.IntegrationDischarge
open PhaseTwo.Chart PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open IsLocalRing

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {x : R →ₐ[K] K} {y : S →ₐ[K] K}

def awayGerm (x : R →ₐ[K] K) {a : R} (ha : x a ≠ 0) :
    Localization.Away a →ₐ[K] Stalk x :=
  awayLiftAlgHom (η x) (η_unit x ha)

theorem awayGerm_comp {a : R} (ha : x a ≠ 0) :
    (awayGerm x ha).comp (loc K a) = η x := loc_eval _

theorem awayGerm_eval {a : R} (ha : x a ≠ 0) {v : Localization.Away a →ₐ[K] K}
    (hv : v.comp (loc K a) = x) : (Germ.eval x).comp (awayGerm x ha) = v := by
  apply loc_ext
  rw [AlgHom.comp_assoc, awayGerm_comp, hv]
  exact (Formal.localArrow x).point

theorem awayGerm_jet {a : R} (ha : x a ≠ 0) :
    JetAt (awayGerm x ha) (Germ.eval x) := by
  apply jet_ascend (f := loc K a) _ (loc_jet _)
  rw [awayGerm_comp]
  exact (Formal.localArrow x).jet

theorem point_local {F : Stalk x →ₐ[K] Stalk y}
    (h : (Germ.eval y).comp F = Germ.eval x) : IsLocalHom F.toRingHom := by
  constructor
  intro b hb
  apply Germ.unit
  rw [← h]
  exact (hb.map (Germ.eval y)).ne_zero

/-- This uses the given map g, including the data on the target open.
The uniqueness clause is among all algebra maps satisfying the square. -/
theorem chart_germ {a : R} {d : S} {v : Localization.Away d →ₐ[K] K}
    {g : Localization.Away a →ₐ[K] Localization.Away d}
    (ha : x a ≠ 0) (hd : y d ≠ 0) (hy : v.comp (loc K d) = y)
    (hx : (v.comp g).comp (loc K a) = x) (hc : Certificate g) :
    ∃ F : Arrow (Germ.eval x) (Germ.eval y),
      IsLocalHom F.f.toRingHom ∧
      F.f.comp (awayGerm x ha) = (awayGerm y hd).comp g ∧
      ∀ L : Stalk x →ₐ[K] Stalk y,
        L.comp (awayGerm x ha) = (awayGerm y hd).comp g → L = F.f := by
  let b := ((awayGerm y hd).comp g).comp (loc K a)
  have hp : (Germ.eval y).comp b = x := by
    rw [show b = _ from rfl, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
      awayGerm_eval hd hy, hx]
  have hj : JetAt b (Germ.eval y) := by
    apply JetAt.comp
    · apply (awayGerm_jet hd).comp
      rw [awayGerm_eval hd hy]
      exact hc.jet v
    · exact loc_jet _
  have hu : ∀ s : Den x, IsUnit (b s) := by
    intro s
    apply Germ.unit
    change ((Germ.eval y).comp b) s ≠ 0
    rw [hp]
    exact s.property
  let L : Stalk x →ₐ[K] Stalk y := IsLocalization.liftAlgHom (M := Den x) (f := b) hu
  have hL : L.comp (η x) = b := by
    apply AlgHom.ext
    intro t
    exact IsLocalization.lift_eq (M := Den x) (S := RingAt x) (g := b.toRingHom) hu t
  have hpoint : (Germ.eval y).comp L = Germ.eval x := by
    apply Formal.local_ext
    rw [AlgHom.comp_assoc, hL, hp]
    exact (Formal.localArrow x).point.symm
  have hjet : JetAt L (Germ.eval y) := by
    apply jet_ascend (f := η x)
    · rwa [hL]
    · rw [hpoint]
      exact (Formal.localArrow x).jet
  refine ⟨⟨L, hpoint, hjet⟩, point_local hpoint, ?_, ?_⟩
  · apply loc_ext
    rw [AlgHom.comp_assoc, awayGerm_comp]
    exact hL
  · intro M hM
    apply Formal.local_ext
    change M.comp (η x) = L.comp (η x)
    rw [hL, ← awayGerm_comp ha, ← AlgHom.comp_assoc, hM]

/-- Use the release's map on the inverse limit and compare it to the
actual adic modules on the localized rings. -/
abbrev AtCompletion (x : R →ₐ[K] K) :=
  AdicCompletion (maximalIdeal (Stalk x)) (Stalk x)

def adicAlong (F : Arrow (Germ.eval x) (Germ.eval y)) :
    AtCompletion x ≃ₗ[K] AtCompletion y :=
  (localAdic x).trans ((Formal.iso F).toLinearEquiv.trans (localAdic y).symm)

theorem adicAlong_apply (F : Arrow (Germ.eval x) (Germ.eval y)) (z : AtCompletion x) :
    localAdic y (adicAlong F z) = Formal.iso F (localAdic x z) :=
  (localAdic y).apply_symm_apply _

theorem adicAlong_of (F : Arrow (Germ.eval x) (Germ.eval y)) (t : Stalk x) :
    adicAlong F (AdicCompletion.of _ _ t) = AdicCompletion.of _ _ (F.f t) := by
  apply (localAdic y).injective
  rw [adicAlong_apply]
  exact Formal.pull_complete F.point t

theorem adicAlong_mul (F : Arrow (Germ.eval x) (Germ.eval y)) (a b c : AtCompletion x) :
    (∀ n, coordinate _ n a * coordinate _ n b = coordinate _ n c) ↔
      ∀ n, coordinate _ n (adicAlong F a) * coordinate _ n (adicAlong F b) =
        coordinate _ n (adicAlong F c) := by
  rw [localAdic_mul x, localAdic_mul y, adicAlong_apply, adicAlong_apply, adicAlong_apply,
    ← map_mul (Formal.iso F), (Formal.iso F).injective.eq_iff]

/-- On each positive exponent the specified germ map gives the actual value
of the completion comparison. The zero exponent is a singleton. -/
theorem adicAlong_coordinate (F : Arrow (Germ.eval x) (Germ.eval y))
    (z : AtCompletion x) (n : ℕ) (t : Stalk x)
    (ht : coordinate _ (n+1) z = Ideal.Quotient.mk _ t) :
    coordinate _ (n+1) (adicAlong F z) = Ideal.Quotient.mk _ (F.f t) := by
  apply (stageJet (eval_ker y) n).injective
  change projectJet (Germ.eval y) n (localAdic y (adicAlong F z)) = jet _ n (F.f t)
  rw [adicAlong_apply]
  change Formal.jets F.point n (stageJet (eval_ker x) n (coordinate _ (n+1) z)) = _
  rw [ht, stageJet_mk, Formal.jets_apply]

theorem model_arrow (h : SchemeModelAt x y) :
    ∃ F : Arrow (Germ.eval x) (Germ.eval y), IsLocalHom F.f.toRingHom := by
  obtain ⟨_, _, _, _, ha, hd, hy, hx, hc, _⟩ := h
  obtain ⟨F, hl, _⟩ := chart_germ ha hd hy hx hc
  exact ⟨F, hl⟩

end
end SchemeMarked

#print axioms SchemeMarked.chart_germ
#print axioms SchemeMarked.adicAlong
#print axioms SchemeMarked.adicAlong_of
#print axioms SchemeMarked.adicAlong_mul
#print axioms SchemeMarked.adicAlong_coordinate
#print axioms SchemeMarked.model_arrow
