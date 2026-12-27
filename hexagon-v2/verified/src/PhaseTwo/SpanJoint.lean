import PhaseTwo.SpanLong

/-! # Two orthogonal short roots sum to a long root unless the longs are orthogonal -/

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


variable (B : Block d W) {c : F.P}
include B

theorem Block.touches_long (ha : B.short a) : ∃ b, B.long b ∧ d.metric b a ≠ 0 := by
  obtain ⟨y,hy,hm,hp⟩ := B.mixed.support
  have he : d.metric y B.z ≠ 0 := mt (orthogonal_metric B.mixed.root y).mpr hp
  have hi : B.inside y := B.member B.z_long.1 ((d.mem_signedRoots y).mpr (.inl hy))
    (by rw [d.metric_symm]; exact he)
  obtain ⟨w,hw,rfl⟩ := B.short_move ⟨hi,hm⟩ ha
  exact ⟨_,B.long_weyl hw B.z_long,by rw [weyl_metric hw,d.metric_symm]; exact he⟩

theorem Block.a_long_step (hx : B.long b)
    (hxy : d.metric b c ≠ 0)
    (h : ∃ r, B.long r ∧ d.metric r a ≠ 0 ∧ d.metric r b ≠ 0) :
    ∃ r, B.long r ∧ d.metric r a ≠ 0 ∧ d.metric r c ≠ 0 := by
  obtain ⟨r,hr,h₁,h₂⟩ := h
  by_cases hc : d.metric r c = 0
  · by_cases hb : d.metric b a = 0
    · have hz : Lattice.pair r (signedCoroot d b) ≠ 0 := by
        intro he
        have k := metric_pair_signed B.sign (B.signed hx.1) r
        rw [he,zero_mul] at k
        omega
      refine ⟨_,B.reflect_long (B.signed hx.1) hr,?_,?_⟩
      · rw [signedReflection_apply,d.metric_sub,d.metric_smul,hb,mul_zero,sub_zero]
        exact h₁
      rw [signedReflection_apply,d.metric_sub,d.metric_smul,hc,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero hz hxy)
    exact ⟨_,hx,hb,hxy⟩
  exact ⟨r,hr,h₁,hc⟩

theorem Block.joint (hn : ¬ B.flat) (ha : B.short a) (hb : B.short b) :
    ∃ r, B.long r ∧ d.metric r a ≠ 0 ∧ d.metric r b ≠ 0 := by
  obtain ⟨x,hx,h₁⟩ := B.touches_long ha
  obtain ⟨y,hy,h₂⟩ := B.touches_long hb
  let P := fun t => ∃ r, B.long r ∧ d.metric r a ≠ 0 ∧ d.metric r t ≠ 0
  have p : P x := ⟨x,hx,h₁,(signedRoot_metric_pos (B.signed hx.1)).ne'⟩
  obtain ⟨z,hz,ha',hy'⟩ := B.long_step (P := P) hn hx hy p
    (fun _ _ hu _ h he => B.a_long_step hu he h)
  by_cases h₃ : d.metric y a = 0
  · by_cases h₄ : d.metric z b = 0
    · have h₅ : Lattice.pair z (signedCoroot d y) ≠ 0 := by
        intro he
        have k := metric_pair_signed B.sign (B.signed hy.1) z
        rw [he,zero_mul] at k
        omega
      refine ⟨_,B.reflect_long (B.signed hy.1) hz,?_,?_⟩
      · rw [signedReflection_apply,d.metric_sub,d.metric_smul,h₃,mul_zero,sub_zero]
        exact ha'
      rw [signedReflection_apply,d.metric_sub,d.metric_smul,h₄,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero h₅ h₂)
    exact ⟨z,hz,ha',h₄⟩
  exact ⟨y,hy,h₃,h₂⟩

theorem Block.positive_touch (ha : B.short a) (hb : B.long b) (hne : d.metric b a ≠ 0) :
    d.metric a b = d.metric a a ∨ d.metric a b = -d.metric a a := by
  have h := metric_pair_signed B.sign (B.signed hb.1) a
  rw [← B.long_norm hb,B.short_norm ha] at h
  rw [d.metric_symm] at hne
  rcases B.signed_touch ha hb hne with h'|h' <;> rw [h'] at h <;> omega

theorem Block.joint_signed (hn : ¬ B.flat) (ha : B.short a) (hb : B.short b)
    (horth : d.metric a b = 0) :
    ∃ c, B.long c ∧ d.metric a c = d.metric a a ∧ d.metric b c = d.metric b b := by
  obtain ⟨r,hr,h₁,h₂⟩ := B.joint hn ha hb
  obtain ⟨u,hu,he,hh⟩ : ∃ u, B.long u ∧ d.metric a u = d.metric a a ∧ d.metric u b ≠ 0 := by
    rcases B.positive_touch ha hr h₁ with h|h
    · exact ⟨_,hr,h,h₂⟩
    exact ⟨_,B.long_neg hr,by rw [metric_neg_right,h,neg_neg],by rw [d.metric_neg,neg_ne_zero]; exact h₂⟩
  rcases B.positive_touch hb hu hh with h|h
  · exact ⟨_,hu,he,h⟩
  have hk : Lattice.pair u (signedCoroot d b) = -2 := by
    apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed hb.1)).ne'
    rw [metric_pair_signed B.sign (B.signed hb.1),d.metric_symm u b,h]
    ring
  refine ⟨_,B.reflect_long (B.signed hb.1) hu,?_,?_⟩
  · rw [signedReflection_apply,metric_sub_right,metric_smul_right,horth,mul_zero,sub_zero,he]
  rw [signedReflection_apply,metric_sub_right,metric_smul_right,h,hk]
  omega

theorem Block.orthogonal_sum (hn : ¬ B.flat) (ha : B.short a) (hb : B.short b)
    (horth : d.metric a b = 0) : B.long (a+b) := by
  obtain ⟨c,hc,ha',hb'⟩ := B.joint_signed hn ha hb horth
  have he : c = a+b := by
    apply sub_eq_zero.mp
    apply (metric_eq_zero_iff d _).mp
    have hm := (B.long_norm hc).symm.trans (B.short_norm ha)
    have ht := B.same_norm ha hb
    rw [d.metric_sub,metric_sub_right,d.metric_symm c (a+b),metric_sub_right,
      d.metric_add a b c,ha',hb',d.metric_add a b (a+b),metric_add_right,metric_add_right,
      horth,d.metric_symm b a,horth]
    omega
  exact he ▸ hc

end
end PhaseTwo.Span
