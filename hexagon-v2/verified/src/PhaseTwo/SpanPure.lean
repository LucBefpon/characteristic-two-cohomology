import PhaseTwo.SpanSamples

/-! # Isolating selected root directions with the translated probes -/

namespace PhaseTwo.Span
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open CharTwo.PhaseTwo.AC

open CharTwo.AstraSprint.Orbit PhaseTwo.Orbit CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep
variable {W : Submodule K G.lie} {x : Null G} {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
open CharTwo.Extension.OrbitGeometry


variable {B : Block d W} (D : LineData B)

structure Pure (d : F.Data) (a : F.P) (l : Module.Dual K G.lie) : Prop where
  proj : ∀ v, l v = l (d.weightProj a v)
  ne : ∀ {v}, F.T.Weight a v → v ≠ 0 → l v ≠ 0

theorem LineData.input (ha : B.short a) :
    ∃ i, F.T.Weight a (D.U i) ∧ D.U i ≠ 0 := by
  obtain ⟨w,hw,rfl⟩ := B.short_move D.peak.short ha
  obtain ⟨g,hg⟩ := d.reflections_normalize hw
  change F.Implements g w at hg
  refine ⟨g,hg.adjoint D.e_weight,?_⟩
  change localAd g D.e ≠ 0
  intro h
  apply D.plus
  change D.e = 0
  simpa only [← localAd_mul,inv_mul_cancel,localAd_one,map_zero] using congrArg (localAd g⁻¹) h

theorem LineData.output (ha : B.short a) : ∃ j, Pure d a (D.L j) := by
  obtain ⟨w,hw,he⟩ := B.short_move ha (B.short_neg D.peak.short)
  obtain ⟨g,hg⟩ := d.reflections_normalize hw
  change F.Implements g w at hg
  refine ⟨g⁻¹,?_,?_⟩
  · intro v
    rw [LineData.L,LinearMap.comp_apply,LinearMap.comp_apply,inv_inv,
      ← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    let y := d.weightProj b v
    change D.φ (localAd g y) = D.φ (localAd g (d.weightProj a y))
    have hy : F.T.Weight b y := d.weightProj_weight _ _
    by_cases hb : a = b
    · rw [hb,d.weightProj_same hy]
    have hne : -D.a ≠ w b := by
      intro h
      apply hb
      apply sub_eq_zero.mp
      apply (metric_eq_zero_iff d _).mp
      rw [← weyl_metric hw,map_sub,he,h,sub_self]
      exact (metric_eq_zero_iff d _).mpr rfl
    rw [d.weightProj_other hb hy,map_zero,map_zero,LineData.φ,LinearMap.comp_apply,
      d.weightProj_other hne (hg.adjoint hy),map_zero]
  intro v hv hne
  rw [LineData.L,LinearMap.comp_apply,inv_inv]
  have h : F.T.Weight (-D.a) (localAd g v) := he ▸ hg.adjoint hv
  let := B.red.domain
  obtain ⟨rank,_⟩ := root_structure K G B.red F d
  have hf : D.f ≠ 0 := fun h => one_ne_zero (D.φ_f.symm.trans (by rw [h,map_zero]))
  obtain ⟨c,hc⟩ := rank.spans (neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1)
    D.f_weight hf h
  rw [hc,map_smul,D.φ_f,smul_eq_mul,mul_one]
  intro hc'
  rw [hc',zero_smul] at hc
  apply hne
  simpa only [← localAd_mul,inv_mul_cancel,localAd_one,map_zero] using congrArg (localAd g⁻¹) hc

theorem LineData.φ_proj (v : G.lie) : d.weightProj (-D.a) v = D.φ v • D.f := by
  let := B.red.domain
  obtain ⟨rank,_⟩ := root_structure K G B.red F d
  have hf : D.f ≠ 0 := fun h => one_ne_zero (D.φ_f.symm.trans (by rw [h,map_zero]))
  obtain ⟨c,hc⟩ := rank.spans (neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1)
    D.f_weight hf (d.weightProj_weight (-D.a) v)
  rw [LineData.φ,LinearMap.comp_apply,hc,map_smul,show D.ℓ D.f = 1 from D.norm,smul_eq_mul,mul_one]

theorem LineData.detect_of_bracket (hb : B.short b) (hc : B.short (b + -D.a))
    (hn : ∀ v : G.lie, F.T.Weight b v → v ≠ 0 → G.model.ad v D.f ≠ 0) : Detect D := by
  obtain ⟨i,hi,hi'⟩ := D.input hb
  obtain ⟨j,hj⟩ := D.output hc
  refine ⟨i,j,_,hj.ne (hi.ad D.f_weight) (hn _ hi hi'),fun v => ?_⟩
  rw [G.model.ad_symm v,hj.proj,d.weightProj_ad hi,D.φ_proj,map_smul,map_smul,smul_eq_mul,mul_comm]

theorem LineData.off (ha : B.long a) {i j : G.Point K}
    (hi : F.T.Weight b (D.U i)) (hj : Pure d (b+a) (D.L j)) {v : G.lie} (hv : v ∈ B.core) :
    D.L j (G.model.ad v (D.U i)) = 0 := by
  have hz : d.weightProj a v = 0 := by
    by_contra hn
    have hm := d.adSplit.proj_mem (S := W) (fun t _ _ ht => B.stable t ht) hv.1 a
    exact ha.2 ⟨_,hm,hn,d.weightProj_weight _ _⟩
  rw [G.model.ad_symm,hj.proj,d.weightProj_ad hi,hz,map_zero,map_zero]

end
end PhaseTwo.Span
