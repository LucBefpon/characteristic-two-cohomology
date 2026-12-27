import SchemeMarkedCharts
import SchemeMarkedSpectrum
import PhaseTwo.EtaleNeighborhoodOpen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Principal open charts as maps on the actual open sets

Compare the local map on the two original stalks with the map on the
stalks of the two principal open coordinate rings. Check the same map
of principal spectra as a continuous open surjection with marked points.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.OrbitOpen PhaseTwo.Chart PhaseTwo.Etale PhaseTwo.EtaleNeighborhood
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]
    {x : R →ₐ[K] K} {y : S →ₐ[K] K} {a : R} {d : S}

def principal (a : R) :
    PrimeSpectrum (Localization.Away a) ≃ₜ ↥(PrimeSpectrum.basicOpen a) :=
  (PrimeSpectrum.localization_away_isOpenEmbedding (Localization.Away a) a).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a))

theorem principal_apply (a : R) (P : PrimeSpectrum (Localization.Away a)) :
    (principal a P).val = PrimeSpectrum.comap (algebraMap R (Localization.Away a)) P := rfl

def openMark (x : R →ₐ[K] K) (ha : x a ≠ 0) : ↥(PrimeSpectrum.basicOpen a) :=
  ⟨primeOf x, (PrimeSpectrum.mem_basicOpen _ _).mpr ha⟩

theorem principal_mark (ha : x a ≠ 0) {u : Localization.Away a →ₐ[K] K}
    (hx : u.comp (loc K a) = x) : principal a (primeOf u) = openMark x ha :=
  Subtype.ext (congrArg primeOf hx)

/-- The map D(d) → D(a) represented by g, with no restriction to closed points. -/
def chartSpec (g : Localization.Away a →ₐ[K] Localization.Away d) :
    ↥(PrimeSpectrum.basicOpen d) → ↥(PrimeSpectrum.basicOpen a) :=
  principal a ∘ PrimeSpectrum.comap g.toRingHom ∘ (principal d).symm

theorem chartSpec_apply (g : Localization.Away a →ₐ[K] Localization.Away d)
    (P : PrimeSpectrum (Localization.Away d)) :
    chartSpec g (principal d P) = principal a (PrimeSpectrum.comap g.toRingHom P) := by
  simp only [chartSpec, Function.comp_apply, Homeomorph.symm_apply_apply]

variable {v : Localization.Away d →ₐ[K] K}
    {g : Localization.Away a →ₐ[K] Localization.Away d}

theorem chartSpec_mark (ha : x a ≠ 0) (hd : y d ≠ 0)
    (hy : v.comp (loc K d) = y) (hx : (v.comp g).comp (loc K a) = x) :
    chartSpec g (openMark y hd) = openMark x ha := by
  rw [← principal_mark hd hy, chartSpec_apply]
  exact principal_mark ha hx

theorem chartSpec_open [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (hg : Certificate g) (hf : Fppf g.toRingHom) :
    Continuous (chartSpec g) ∧ IsOpenMap (chartSpec g) ∧ Function.Surjective (chartSpec g) := by
  let := loc_type K a
  let := loc_type K d
  exact ⟨(principal a).continuous.comp
      ((PrimeSpectrum.continuous_comap _).comp (principal d).symm.continuous),
    (principal a).isOpenMap.comp ((PhaseTwo.EtaleNeighborhood.isOpenMap hg).comp
      (principal d).symm.isOpenMap),
    (principal a).surjective.comp ((fppf_spectrum hf).comp (principal d).symm.surjective)⟩

section Local
variable {u : Localization.Away a →ₐ[K] K} (ha : x a ≠ 0) (hx : u.comp (loc K a) = x)

theorem restrict_away (ha : x a ≠ 0) (hx : u.comp (loc K a) = x) :
    (germMap (loc K a) hx).comp (awayGerm x ha) = η u := by
  apply loc_ext
  rw [AlgHom.comp_assoc, awayGerm_comp]
  exact AlgHom.ext (germMap_base (loc K a) hx)

/-- The actual map of germs from restricting to a principal open is invertible. -/
theorem restrict_bijective (ha : x a ≠ 0) (hx : u.comp (loc K a) = x) :
    Function.Bijective (germMap (loc K a) hx) := by
  have hu : ∀ s : Den u, IsUnit (awayGerm x ha s) := by
    intro s
    apply Germ.unit
    change ((Germ.eval x).comp (awayGerm x ha)) s ≠ 0
    rw [awayGerm_eval ha hx]
    exact s.property
  let I : Stalk u →ₐ[K] Stalk x :=
    IsLocalization.liftAlgHom (M := Den u) (f := awayGerm x ha) hu
  have hI : I.comp (η u) = awayGerm x ha := by
    apply AlgHom.ext
    intro b
    exact IsLocalization.lift_eq (M := Den u) (S := RingAt u)
      (g := (awayGerm x ha).toRingHom) hu b
  let L := germMap (loc K a) hx
  have h₁ : I.comp L = AlgHom.id K (Stalk x) := by
    apply Formal.local_ext
    have hL : L.comp (η x) = (η u).comp (loc K a) := AlgHom.ext (germMap_base _ hx)
    rw [AlgHom.comp_assoc, hL, ← AlgHom.comp_assoc, hI, awayGerm_comp]
    rfl
  have h₂ : L.comp I = AlgHom.id K (Stalk u) := by
    apply Formal.local_ext
    rw [AlgHom.comp_assoc, hI]
    exact restrict_away ha hx
  exact ⟨Function.LeftInverse.injective (g := I) (fun b => DFunLike.congr_fun h₁ b),
    Function.RightInverse.surjective (g := I) (fun b => DFunLike.congr_fun h₂ b)⟩

def openStalk (ha : x a ≠ 0) (hx : u.comp (loc K a) = x) : Stalk x ≃ₐ[K] Stalk u :=
  AlgEquiv.ofBijective _ (restrict_bijective ha hx)

end Local

theorem chart_stalk_square (ha : x a ≠ 0) (hd : y d ≠ 0)
    (hy : v.comp (loc K d) = y) (hx : (v.comp g).comp (loc K a) = x)
    (F : Stalk x →ₐ[K] Stalk y)
    (hF : F.comp (awayGerm x ha) = (awayGerm y hd).comp g) :
    (germMap g (q := v) rfl).comp (openStalk ha hx).toAlgHom =
      (openStalk hd hy).toAlgHom.comp F := by
  have h : ((germMap g (q := v) rfl).comp (openStalk ha hx).toAlgHom).comp (awayGerm x ha) =
      ((openStalk hd hy).toAlgHom.comp F).comp (awayGerm x ha) := by
    have hr : (openStalk ha hx).toAlgHom.comp (awayGerm x ha) = η (v.comp g) :=
      restrict_away ha hx
    have hs : (openStalk hd hy).toAlgHom.comp (awayGerm y hd) = η v :=
      restrict_away hd hy
    rw [AlgHom.comp_assoc, hr, AlgHom.comp_assoc, hF, ← AlgHom.comp_assoc, hs]
    exact AlgHom.ext (germMap_base _ rfl)
  apply Formal.local_ext
  rw [← awayGerm_comp ha, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, h]

end
end SchemeMarked

#print axioms SchemeMarked.principal_mark
#print axioms SchemeMarked.chartSpec_apply
#print axioms SchemeMarked.chartSpec_mark
#print axioms SchemeMarked.chartSpec_open
#print axioms SchemeMarked.openStalk
#print axioms SchemeMarked.chart_stalk_square
