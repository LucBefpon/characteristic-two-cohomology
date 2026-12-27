import PhaseTwo.ManuscriptBoundRootCancel

/-! # Corollary 10.3, root multiplicity from the geometric hypotheses -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol PhaseTwo.Manuscript.Forms
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)}

open Point Polynomial Path Path.Scaled CharTwo.AffineGroup.Flag.Data.ExtremeOrbit
open scoped Pointwise

variable [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V]
  {π : Action K (G.Point K) V} {a i j : F.P} {x y : V} {v w : G.lie}
  {P Q : G.Point K[X]} (E : d.ExtremeOrbit π i x) (geom : Geometry d)
variable [Algebra.FiniteType K A] [IsDomain A]
include E geom

/- Cancellation forces linear dependence of negative directions.
Reflection gives both signs, and the zero space is toral. -/
theorem dependent (ha : a ∈ d.roots) (p : F.WeightPath (-a) v)
    (q : F.WeightPath (-a) w) (hv : v ≠ 0) (hq : ¬ ∀ t, specializeAt t q.path ∈ F.plus) :
    ∃ c : K, c ≠ 0 ∧ c • v + w = 0 := by
  have hn := geom.support.signed.asymmetric ha
  have h₀ := neg_ne_zero.mpr ((d.positive _).mp ha).1
  obtain ⟨c,hc',hu⟩ := cancel E geom h₀ p.scaled q.scaled (p.moves h₀ hv hn) hq
  exact ⟨c,hc',by_contra fun he => (p.combination q c).moves h₀ he hn hu⟩

theorem negative_spans (ha : a ∈ d.roots) (hv : v ≠ 0)
    (hp : F.T.Weight (-a) v) (hq : F.T.Weight (-a) w) : ∃ c : K, w = c • v := by
  by_cases hw : w = 0
  · exact ⟨0,by rw [zero_smul,hw]⟩
  have hn := geom.support.signed.asymmetric ha
  have h₀ := neg_ne_zero.mpr ((d.positive _).mp ha).1
  obtain ⟨p⟩ := weight_path geom h₀ hv hp
  obtain ⟨q⟩ := weight_path geom h₀ hw hq
  obtain ⟨c,_,he⟩ := dependent E geom ha p q hv (q.moves h₀ hw hn)
  exact ⟨-c,by rw [neg_smul];exact eq_neg_of_add_eq_zero_right he⟩

theorem spans (ha : a ∈ d.signedRoots) (hv : v ≠ 0)
    (hp : F.T.Weight a v) (hq : F.T.Weight a w) : ∃ c : K, w = c • v := by
  rcases (d.mem_signedRoots _).mp ha with h|h
  · obtain ⟨g,hg⟩ := d.reflection_normalizes _ h
    have hu := Implements.adjoint hg hp
    have ht := Implements.adjoint hg hq
    rw [d.reflection_neg _ h] at hu ht
    obtain ⟨c,he⟩ := negative_spans E geom h ((localAdEquiv g).map_ne_zero_iff.mpr hv) hu ht
    refine ⟨c,(localAdEquiv g).injective ?_⟩
    change localAd g w = localAd g (c • v)
    rw [map_smul,he]
    rfl
  exact negative_spans E geom h hv (by rwa [neg_neg]) (by rwa [neg_neg])

theorem root_onto : Function.Surjective d.rootEmbedding := by
  intro y
  change y ∈ LinearMap.range d.rootEmbedding
  obtain ⟨S,u,hu,he⟩ := ad_expansion F.T y
  rw [← he]
  refine (LinearMap.range d.rootEmbedding).sum_mem fun b hb => ?_
  obtain ⟨hw,hv⟩ := hu b hb
  by_cases h : b = 0
  · subst b
    exact ⟨(⟨_,geom.central _ hw⟩,0),by simp [rootEmbedding_apply]⟩
  let j : d.signedRoots := ⟨b,(d.mem_signedRoots _).mpr (geom.support b h _ hv hw)⟩
  obtain ⟨c,hh⟩ := spans E geom j.property (d.signedVector_ne j) (d.signedVector_weight j) hw
  rw [hh]
  exact (LinearMap.range d.rootEmbedding).smul_mem c (d.rootEmbedding_contains j)

omit E geom in
/-- No root multiplicity condition is needed on top of the given
geometric data for Corollary 10.3, in any characteristic. -/
theorem root_rank (g : Geometry d) : d.RootRank := by
  obtain ⟨_,_,_,_,_,_,E⟩ := extremeOrbit d g.central
  let := finiteLie G
  rw [RootRank,← PhaseTwo.ManuscriptSpringer.columns_rank]
  exact LinearMap.finrank_le_finrank_of_surjective (root_onto E g)

end
end PhaseTwo.ManuscriptBound
