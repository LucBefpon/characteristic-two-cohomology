import PhaseTwo.SpanInside

/-! # When the long roots are not orthogonal they form a connected subsystem -/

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

def Block.flat : Prop :=
  ∀ ⦃u v⦄, B.long u → B.long v → u ≠ v → u ≠ -v → d.metric u v = 0

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem same_pair (hs : d.Signed) (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (h : d.metric a a = d.metric b b) :
    Lattice.pair a (signedCoroot d b) = Lattice.pair b (signedCoroot d a) := by
  apply mul_right_cancel₀ (signedRoot_metric_pos hb).ne'
  rw [metric_pair_signed hs hb,d.metric_symm a b,← h,metric_pair_signed hs ha]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem same_pair_le (hs : d.Signed) (hd : d.NoDouble)
    (ha : a ∈ d.signedRoots) (hb : b ∈ d.signedRoots)
    (h : d.metric a a = d.metric b b) (hne : a ≠ b) (hnm : a ≠ -b) :
    -1 ≤ Lattice.pair a (signedCoroot d b) ∧ Lattice.pair a (signedCoroot d b) ≤ 1 := by
  have k := pair_mul_pair_bounds hs hd ha hb hne hnm
  rw [← same_pair hs ha hb h] at k
  constructor <;> nlinarith

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem weyl_metric {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) (x y : F.P) :
    d.metric (w x) (w y) = d.metric x y := by
  induction hw using Submonoid.closure_induction generalizing x y with
  | mem s hs =>
    obtain ⟨u, hu, rfl⟩ := hs
    exact d.metric_invariant hu x y
  | one => rfl
  | mul u v _ _ ihu ihv =>
    change d.metric (u (v x)) (u (v y)) = d.metric x y
    rw [ihu,ihv]

include B

theorem Block.long_weyl {w : Module.End ℤ F.P} (hw : w ∈ d.reflections)
    (ha : B.long a) : B.long (w a) := by
  induction hw using Submonoid.closure_induction generalizing a with
  | mem s hs =>
    obtain ⟨u,hu,rfl⟩ := hs
    simpa only [signedReflection_eq_rootReflection d hu] using
      B.reflect_long ((d.mem_signedRoots _).mpr (.inl hu)) ha
  | one => exact ha
  | mul u v _ _ ihu ihv => exact ihu (ihv ha)

theorem Block.short_weyl {w : Module.End ℤ F.P} (hw : w ∈ d.reflections)
    (ha : B.short a) : B.short (w a) := by
  induction hw using Submonoid.closure_induction generalizing a with
  | mem s hs =>
    obtain ⟨u,hu,rfl⟩ := hs
    simpa only [signedReflection_eq_rootReflection d hu] using
      B.reflect_short ((d.mem_signedRoots _).mpr (.inl hu)) ha
  | one => exact ha
  | mul u v _ _ ihu ihv => exact ihu (ihv ha)

theorem Block.neighbor (hn : ¬ B.flat) (ha : B.long a) :
    ∃ b, B.long b ∧ (Lattice.pair a (signedCoroot d b) = 1 ∨
      Lattice.pair a (signedCoroot d b) = -1) := by
  unfold Block.flat at hn
  push Not at hn
  obtain ⟨u,v,hu,hv,hne,hnm,he⟩ := hn
  have k := same_pair_le B.sign B.rank.2 (B.signed hu.1) (B.signed hv.1)
    ((B.long_norm hu).symm.trans (B.long_norm hv)) hne hnm
  obtain ⟨w,hw,rfl⟩ := B.long_move hu ha
  have hq : Lattice.pair (w u) (signedCoroot d (w v)) =
      Lattice.pair u (signedCoroot d v) := by
    apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed (B.long_weyl hw hv).1)).ne'
    rw [metric_pair_signed B.sign (B.signed (B.long_weyl hw hv).1),weyl_metric hw,
      weyl_metric hw,metric_pair_signed B.sign (B.signed hv.1)]
  have hz : Lattice.pair u (signedCoroot d v) ≠ 0 := by
    intro h
    have k' := metric_pair_signed B.sign (B.signed hv.1) u
    rw [h,zero_mul] at k'
    omega
  exact ⟨_,B.long_weyl hw hv,by omega⟩

theorem Block.reflection_link {P : F.P → Prop} (hn : ¬ B.flat) (ha : B.long a)
    (hb : b ∈ d.signedRoots) (hp : P a)
    (step : ∀ ⦃u v⦄, B.long u → B.long v → P u → d.metric u v ≠ 0 → P v) :
    P (signedReflection d b a) := by
  have hsa := B.signed ha.1
  have hl := B.reflect_long hb ha
  by_cases hz : d.metric a (signedReflection d b a) = 0
  · rw [signedReflection_apply,metric_sub_right,metric_smul_right] at hz
    have hpos := signedRoot_metric_pos hsa
    have hba : B.inside b := B.member ha.1 hb (by intro h; rw [h,mul_zero] at hz; omega)
    have hs : B.short b := by
      refine ⟨hba,by_contra fun hm => ?_⟩
      have hma := (B.long_norm ha).symm.trans (B.long_norm ⟨hba,hm⟩)
      have k := metric_pair_signed B.sign hb a
      rw [← hma] at k
      have hq : (Lattice.pair a (signedCoroot d b))^2 = 2 := by
        apply mul_right_cancel₀ hpos.ne'
        rw [sq,mul_assoc,k,← mul_assoc,mul_comm _ 2,mul_assoc]
        omega
      obtain ⟨h₁,h₂⟩ := abs_pair_le_three B.sign B.rank.2 hsa hb
      interval_cases Lattice.pair a (signedCoroot d b) <;> norm_num at hq
    obtain ⟨c,hc,he⟩ := B.neighbor hn ha
    have hsc := B.signed hc.1
    have hpc : P c := step ha hc hp (by
      intro h
      have h' := metric_pair_signed B.sign hsc a
      rw [h] at h'
      have := signedRoot_metric_pos hsc
      rcases he with e|e <;> rw [e] at h' <;> omega)
    refine step hc hl hpc ?_
    intro h
    have k := metric_pair_signed B.sign hsc (signedReflection d b a)
    rw [d.metric_symm (signedReflection d b a) c,h,mul_zero] at k
    have h₀ := (mul_eq_zero.mp k).resolve_right (signedRoot_metric_pos hsc).ne'
    rw [signedReflection_apply,sub_pair,smul_pair,B.mixed_pair hs ha,mul_assoc] at h₀
    omega
  exact step ha hl hp hz

theorem Block.long_step {P : F.P → Prop} (hn : ¬ B.flat)
    (ha : B.long a) (hb : B.long b) (hp : P a)
    (step : ∀ ⦃u v⦄, B.long u → B.long v → P u → d.metric u v ≠ 0 → P v) : P b := by
  obtain ⟨w,hw,rfl⟩ := B.long_move ha hb
  clear hb
  induction hw using Submonoid.closure_induction generalizing a with
  | mem u hu =>
    obtain ⟨b,hb,rfl⟩ := hu
    simpa only [signedReflection_eq_rootReflection d hb] using
      B.reflection_link hn ha ((d.mem_signedRoots _).mpr (.inl hb)) hp step
  | one => exact hp
  | mul u v _ hv ihu ihv => exact ihu (B.long_weyl hv ha) (ihv ha hp)

end
end PhaseTwo.Span
