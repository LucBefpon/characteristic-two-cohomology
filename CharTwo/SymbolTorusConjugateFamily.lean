import CharTwo.SymbolTorusRegular

/-!
# Dense families detecting a torus

Use the open part of the neutral centralizer whose M-th powers are
regular in the torus. The conjugation differential is onto there.
A torus in the ambient subgroup centralizing one of these points is
contained in the original torus.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K]
  {r : ℕ} {T : G.Torus r} {H : Subgroup (G.Point K)} {t : TorusPoints K r}
  {b : A} {M : ℕ}

theorem RegularAd.tangent (h : T.RegularAd t)
    (hH : G.Closed (H : Set (G.Point K))) (hc : G.Connected (H : Set (G.Point K)))
    (ht : T.τ.range ≤ H) : HitsTangent H (T.central H) (T.τ t) := by
  intro x hx
  obtain ⟨S,v,hv,he⟩ := T.ad_expansion_subgroup ht hx
  have term (i) (hi : i ∈ S) : ∃ w u : G.lie,
      w ∈ subgroupLie H ∧ u ∈ subgroupLie (T.central H) ∧ w+u+localAd (T.τ t) w = v i := by
    obtain ⟨hw,hn,hm⟩ := hv i hi
    by_cases hi : i = 0
    · subst i
      exact ⟨0,_,(subgroupLie H).zero_mem,(T.central_lie hH hc ht).mpr ⟨hm,hw⟩,
        by rw [zero_add,map_zero,add_zero]⟩
    let a := (character i t : K)
    have ha : 1+a ≠ 0 := by
      intro hz
      exact h i _ hw hn hi (add_left_cancel (hz.trans (twice K (1 : K)).symm))
    refine ⟨(1+a)⁻¹ • v i,0,(subgroupLie H).smul_mem _ hm,
      (subgroupLie _).zero_mem,?_⟩
    rw [add_zero,map_smul,hw,← smul_add]
    change (1+a)⁻¹ • (v i + a • v i) = v i
    rw [show v i + a • v i = (1+a) • v i by rw [add_smul,one_smul],inv_smul_smul₀ ha]
  choose! w u hwu using term
  refine ⟨∑ i ∈ S, w i,(subgroupLie H).sum_mem fun i hi => (hwu i hi).1,
    ∑ i ∈ S, u i,(subgroupLie _).sum_mem fun i hi => (hwu i hi).2.1,?_⟩
  rw [map_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← he]
  exact Finset.sum_congr rfl fun i hi => (hwu i hi).2.2

theorem RegularAd.centralizes (h : T.RegularAd t) (s : G.Smooth)
    (hH : G.Closed (H : Set (G.Point K))) (hc : G.Connected (H : Set (G.Point K)))
    (ht : T.τ.range ≤ H) :
    neutral (H ⊓ Subgroup.centralizer {T.τ t}) ≤ T.central H := by
  let C := H ⊓ Subgroup.centralizer {T.τ t}
  have hs : T.central H ≤ C := by
    intro c hcm
    refine ⟨T.central_le H hcm,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ rfl
    exact Subgroup.mem_centralizer_iff.mp (T.central_commutes H hcm) _ ⟨t,rfl⟩
  apply (neutral_connected C).le_of_tangent s (T.central_closed hH)
    (subset_neutral hs (T.central_connected H) (T.central H).one_mem) _ (T.central_connected H)
  intro v hv
  have hv' := lie_mono (neutral_le C) hv
  refine (T.central_lie hH hc ht).mpr ⟨lie_mono inf_le_left hv',?_⟩
  exact h.fixed T (centralizer_ad (lie_mono inf_le_right hv') (Set.mem_singleton _))

/-- The properties of a dense conjugation family needed for torus conjugacy. -/
structure Detecting (T : G.Torus r) (H : Subgroup (G.Point K)) (b : A) : Prop where
  dense : ∀ z : A, (∀ g ∈ conjugatePatch H (T.central H) b, g.eval z = 0) ↔
    ∀ g ∈ H, g.eval z = 0
  detects : ∀ x ∈ T.central H, x.eval b ≠ 0 →
    ∀ {l : ℕ} (S : G.Torus l) (g : G.Point K), (∀ y ∈ S.τ.range, g⁻¹*y*g ∈ H) →
      (∀ y ∈ S.τ.range, x * (g⁻¹*y*g) = (g⁻¹*y*g) * x) →
        ∀ y ∈ S.τ.range, g⁻¹*y*g ∈ T.τ.range

theorem PowerBound.family (p : T.PowerBound H) (s : G.Smooth)
    (hH : G.Closed (H : Set (G.Point K))) (hc : G.Connected (H : Set (G.Point K)))
    (ht : T.τ.range ≤ H) : ∃ b, T.Detecting H b := by
  obtain ⟨M,hM,hp⟩ := p
  obtain ⟨a,⟨u,hu⟩,ha⟩ := T.regular_test
  obtain ⟨t,ht'⟩ := root_exists u hM
  let b := (G.generic^M).eval a
  have hb (g : G.Point K) : g.eval b = (g^M).eval a := by
    change (Point.extend g.eval (G.generic^M)).eval a = _
    rw [map_pow,extend_generic]
  refine ⟨b,fun z => ⟨?_,fun he _ hg => he _ (conjugatePatch_subset (T.central_le _) b hg)⟩,?_⟩
  · have hr : T.RegularAd t := RegularAd.of_pow T (M := M) (ht' ▸ ha u hu)
    have hn : (T.τ t).eval b ≠ 0 := by rw [hb,← map_pow,ht'];exact hu
    exact conjugatePatch_dense s hc (T.central_connected H) (T.central_le _)
      (T.le_central ht ⟨t,rfl⟩) hn (hr.tangent hH hc ht)
  intro x hx hn l S g hg hcomm y hy
  obtain ⟨z,hz⟩ := hp _ hx
  have hr : T.RegularAd z := ha z (by rw [hz,← hb];exact hn)
  let C := H ⊓ Subgroup.centralizer {T.τ z}
  have hle : ∀ y ∈ S.τ.range, (conjugate g).point y ∈ C := by
    intro y hy
    rw [conjugate_at]
    refine ⟨hg _ hy,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ rfl
    rw [hz]
    exact (Commute.pow_left (show Commute x (g⁻¹*y*g) from hcomm _ hy) M).eq
  obtain ⟨w,hw,rfl⟩ := S.pow_surjective hM hy
  have hw' := S.connected_points.into_neutral (conjugate g) hle w hw
  have hpow := hp _ (hr.centralizes s hH hc ht hw')
  rwa [← conjugate_at,map_pow]

end
end CharTwo.AffineGroup.Torus
