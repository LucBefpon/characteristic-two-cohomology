import PhaseTwo.SpanPure

/-! # Nonzero short strings detected by the rank-one coroot -/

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


variable {B : Block d W}

theorem Block.no_increase (ha : B.inside a) (hb : B.short b) (h : 0 ≤ d.metric b a)
    {v : G.lie} (hv : v ∈ B.core) (hw : F.T.Weight (b+a) v) : v = 0 := by
  have hp := signedRoot_metric_pos (B.signed ha)
  have hq := signedRoot_metric_pos (B.signed hb.1)
  have he : d.metric b b < d.metric (b+a) (b+a) := by
    rw [d.metric_add,metric_add_right,metric_add_right,d.metric_symm a b]
    omega
  have hn : b+a ≠ 0 := by
    intro h
    rw [h,(metric_eq_zero_iff d 0).mpr rfl] at he
    omega
  by_contra hn'
  exact ne_of_lt he (B.same_norm hb (B.core_support hv hw hn' hn))

theorem Block.bracket_zero (ha : B.inside a) (hb : B.short b) (h : 0 ≤ d.metric b a)
    {v : G.lie} (hw : F.T.Weight b v) (q : F.Parameter a) : G.model.ad v q.vector = 0 :=
  B.no_increase ha hb h (B.core_stable.term_one d (d.signedRoot_ne ⟨a,B.signed ha⟩)
    q (B.core_short hb hw) hw) (hw.ad q.vector_weight)

theorem coroot_test (ha : a ∈ d.roots) (r : d.Root a) {v : G.lie} (hw : F.T.Weight b v)
    (hm : G.model.ad v r.minus.vector = 0) (hp : G.model.ad v r.plus.vector = 0) :
    (Lattice.pair b (d.coroot a) : K) • v = 0 := by
  rw [← r.coroot_action hw,G.model.ad_symm,← r.coroot_bracket ha,G.model.ad_ad,hm,hp,
    G.model.ad_symm 0,map_zero,map_zero,add_zero]

theorem Block.minus_bracket (ha : B.inside a) (hb : B.short b) (hr : a ∈ d.roots)
    (h : Lattice.pair b (d.coroot a) = 1) (r : d.Root a) {v : G.lie}
    (hw : F.T.Weight b v) (hn : v ≠ 0) : G.model.ad v r.minus.vector ≠ 0 := by
  have he := metric_pair_signed B.sign (B.signed ha) b
  rw [signedCoroot_of_mem_roots d hr,h] at he
  have hp := signedRoot_metric_pos (B.signed ha)
  intro hm
  have h' := coroot_test hr r hw hm (B.bracket_zero ha hb (by omega) hw r.plus)
  rw [h,Int.cast_one,one_smul] at h'
  exact hn h'

theorem Block.plus_bracket (ha : B.inside a) (hb : B.short b) (hr : a ∈ d.roots)
    (h : Lattice.pair b (d.coroot a) = -1) (r : d.Root a) {v : G.lie}
    (hw : F.T.Weight b v) (hn : v ≠ 0) : G.model.ad v r.plus.vector ≠ 0 := by
  have he := metric_pair_signed B.sign (B.signed ha) b
  rw [signedCoroot_of_mem_roots d hr,h] at he
  have hp := signedRoot_metric_pos (B.signed ha)
  intro hm
  have h' := coroot_test hr r hw (B.bracket_zero (B.neg ha) hb
    (by rw [metric_neg_right]; omega) hw r.minus) hm
  rw [h,Int.cast_neg,Int.cast_one,neg_smul,one_smul,neg_eq_zero] at h'
  exact hn h'

def Block.sparse (B : Block d W) : Prop :=
  ∀ ⦃u v⦄, B.short u → B.short v → u ≠ v → u ≠ -v → d.metric u v = 0

theorem Block.nonsparse (h : ¬ B.sparse) (ha : B.short a) :
    ∃ b, B.short b ∧ Lattice.pair b (signedCoroot d a) = 1 := by
  unfold Block.sparse at h
  push Not at h
  obtain ⟨u,v,hu,hv,hne,hnm,he⟩ := h
  have k := same_pair_le B.sign B.rank.2 (B.signed hu.1) (B.signed hv.1)
    (B.same_norm hu hv) hne hnm
  obtain ⟨w,hw,rfl⟩ := B.short_move hv ha
  have hq : Lattice.pair (w u) (signedCoroot d (w v)) =
      Lattice.pair u (signedCoroot d v) := by
    apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed (B.short_weyl hw hv).1)).ne'
    rw [metric_pair_signed B.sign (B.signed (B.short_weyl hw hv).1),weyl_metric hw,
      weyl_metric hw,metric_pair_signed B.sign (B.signed hv.1)]
  have hz : Lattice.pair u (signedCoroot d v) ≠ 0 := by
    intro h
    have k' := metric_pair_signed B.sign (B.signed hv.1) u
    rw [h,zero_mul] at k'
    omega
  by_cases ht : Lattice.pair u (signedCoroot d v) = 1
  · exact ⟨_,B.short_weyl hw hu,hq.trans ht⟩
  exact ⟨_,B.short_neg (B.short_weyl hw hu),by rw [neg_pair,hq]; omega⟩

theorem LineData.detect (D : LineData B) (hn : ¬ B.sparse) : Detect D := by
  obtain ⟨b,hb,he⟩ := B.nonsparse hn D.peak.short
  have h := B.reflect_short (B.signed D.peak.short.1) hb
  rw [signedReflection_apply,he,one_smul,sub_eq_add_neg] at h
  rw [signedCoroot_of_mem_roots d D.peak.root] at he
  exact D.detect_of_bracket hb h fun _ hw hv =>
    B.minus_bracket D.peak.short.1 hb D.peak.root he D.r hw hv

end
end PhaseTwo.Span
