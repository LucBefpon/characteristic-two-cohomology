import PhaseTwo.SpanBlock

/-! # Orthogonality and reflections inside a mixed component -/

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

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Block.outside (hi : B.inside a) (hr : b ∈ d.signedRoots) (ho : ¬ B.inside b) :
    d.metric a b = 0 := by
  have pos {u v : F.P} (hu : u ∈ d.component d.roots B.z) (hv : v ∈ d.roots)
      (hn : v ∉ d.component d.roots B.z) : d.metric u v = 0 :=
    (orthogonal_metric hv u).mp (component_orthogonal hu hv hn)
  rcases hi with hi|hi <;> rcases (d.mem_signedRoots b).mp hr with hp|hn
  · exact pos hi hp (fun e => ho (.inl e))
  · simpa only [metric_neg_right,neg_eq_zero] using pos hi hn (fun e => ho (.inr e))
  · simpa only [d.metric_neg,neg_eq_zero] using pos hi hp (fun e => ho (.inl e))
  simpa only [d.metric_neg,metric_neg_right,neg_neg] using pos hi hn (fun e => ho (.inr e))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Block.member (hi : B.inside a) (hr : b ∈ d.signedRoots) (hn : d.metric a b ≠ 0) :
    B.inside b := by_contra fun h => hn (B.outside hi hr h)

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem Block.inside_span (hi : B.inside a) : a ∈ spanRoots (d.component d.roots B.z) := by
  rcases hi with h|h
  · exact root_in h
  simpa only [neg_neg] using Submodule.neg_mem (spanRoots (d.component d.roots B.z)) (root_in h)

theorem Block.span_inside (hr : b ∈ d.signedRoots)
    (h : b ∈ spanRoots (d.component d.roots B.z)) : B.inside b := by
  rcases (d.mem_signedRoots b).mp hr with hp|hn
  · exact .inl (B.rank.1.subsystem.mem_of_span_component hp h)
  exact .inr (B.rank.1.subsystem.mem_of_span_component hn (Submodule.neg_mem _ h))

theorem Block.reflect (ha : a ∈ d.signedRoots) (hb : B.inside b) :
    B.inside (signedReflection d a b) := by
  apply B.span_inside (signedReflection_mem_signedRoots B.sign ha (B.signed hb))
  rw [signedReflection_apply]
  apply Submodule.sub_mem _ (B.inside_span hb)
  by_cases hm : B.inside a
  · exact Submodule.smul_mem _ _ (B.inside_span hm)
  have h := metric_pair_signed B.sign ha b
  rw [B.outside hb ha hm,mul_zero] at h
  have he := (mul_eq_zero.mp h).resolve_right (signedRoot_metric_pos ha).ne'
  rw [he,zero_smul]
  exact Submodule.zero_mem _

theorem Block.reflected (ha : a ∈ d.signedRoots) (b : F.P) :
    Moved d b (signedReflection d a b) := by
  rcases (d.mem_signedRoots a).mp ha with hp|hn
  · rw [signedReflection_eq_rootReflection d hp]
    exact moved_reflect hp b
  rw [signedReflection_eq_rootReflection_neg B.sign hn]
  exact moved_reflect hn b

theorem Block.reflect_short (ha : a ∈ d.signedRoots) (hb : B.short b) :
    B.short (signedReflection d a b) :=
  ⟨B.reflect ha hb.1,((B.reflected ha b).active B.stable).mp hb.2⟩

theorem Block.reflect_long (ha : a ∈ d.signedRoots) (hb : B.long b) :
    B.long (signedReflection d a b) :=
  ⟨B.reflect ha hb.1,mt ((B.reflected ha b).active B.stable).mpr hb.2⟩

theorem Block.short_of_norm (hi : B.inside a) (he : d.metric B.z B.z = 2 * d.metric a a) :
    B.short a := by
  refine ⟨hi,by_contra fun hn => ?_⟩
  have := B.long_norm ⟨hi,hn⟩
  have := signedRoot_metric_pos (B.signed hi)
  omega

theorem Block.long_of_norm (hi : B.inside a) (he : d.metric B.z B.z = d.metric a a) :
    B.long a := by
  refine ⟨hi,fun h => ?_⟩
  have := B.short_norm ⟨hi,h⟩
  have := signedRoot_metric_pos (B.signed hi)
  omega

theorem Block.mixed_pair (ha : B.short a) (hb : B.long b) :
    Lattice.pair b (signedCoroot d a) = 2 * Lattice.pair a (signedCoroot d b) := by
  have hm := metric_pair_signed B.sign (B.signed hb.1) a
  rw [← B.long_norm hb,B.short_norm ha,d.metric_symm a b] at hm
  apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed ha.1)).ne'
  rw [metric_pair_signed B.sign (B.signed ha.1)]
  rw [← hm]; ring

theorem Block.long_short (ha : B.short a) (hb : B.long b) :
    -1 ≤ Lattice.pair a (signedCoroot d b) ∧ Lattice.pair a (signedCoroot d b) ≤ 1 := by
  have h := abs_pair_le_three B.sign B.rank.2 (B.signed hb.1) (B.signed ha.1)
  rw [B.mixed_pair ha hb] at h
  omega

theorem Block.signed_touch (ha : B.short a) (hb : B.long b)
    (hne : d.metric a b ≠ 0) :
    Lattice.pair a (signedCoroot d b) = 1 ∨ Lattice.pair a (signedCoroot d b) = -1 := by
  have h := B.long_short ha hb
  have h₀ := metric_pair_signed B.sign (B.signed hb.1) a
  by_contra! hn
  rw [show Lattice.pair a (signedCoroot d b) = 0 by omega,zero_mul] at h₀
  omega

end
end PhaseTwo.Span
