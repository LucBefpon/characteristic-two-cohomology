import PhaseTwo.SpanRecord

/-! # Coroot identities on mixed components -/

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


variable {B : Block d W} {c : F.P}

theorem Block.even_short (h : Compatible d W lam) (ha : B.short a) :
    Even (Lattice.pair lam (signedCoroot d a)) := by
  rcases (d.mem_signedRoots a).mp (B.signed ha.1) with hr|hr
  · rw [signedCoroot_of_mem_roots d hr]
    exact h _ hr ha.2
  have he := h _ hr (B.short_neg ha).2
  rw [← signedCoroot_of_mem_roots d hr,signedCoroot_neg B.sign (B.signed ha.1),pair_neg,
    even_iff_two_dvd] at he
  rw [even_iff_two_dvd]
  omega

theorem Block.orthogonal_pair (hi : B.inside a) (hr : b ∈ d.signedRoots) (ho : ¬ B.inside b) :
    Lattice.pair a (signedCoroot d b) = 0 := by
  have he := metric_pair_signed B.sign hr a
  rw [B.outside hi hr ho,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (signedRoot_metric_pos hr).ne'

theorem Block.short_coroot (ha : B.short a) (hb : B.long b)
    (hc : B.long ((2 : ℤ) • a - b)) (lam : F.P) :
    Lattice.pair lam (signedCoroot d a) =
      Lattice.pair lam (signedCoroot d b) +
      Lattice.pair lam (signedCoroot d ((2 : ℤ) • a - b)) := by
  apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed hb.1)).ne'
  rw [add_mul,metric_pair_signed B.sign (B.signed hb.1),← B.long_norm hb,B.long_norm hc,
    metric_pair_signed B.sign (B.signed hc.1),← B.long_norm hc,B.short_norm ha,
    mul_left_comm,metric_pair_signed B.sign (B.signed ha.1),metric_sub_right,metric_smul_right]
  ring

theorem Block.reflect_pair (ha : a ∈ d.roots) (hb : B.inside b) (lam : F.P) :
    Lattice.pair lam (signedCoroot d (d.rootReflection a b)) =
      Lattice.pair lam (signedCoroot d b) -
        Lattice.pair lam (d.coroot a) * Lattice.pair a (signedCoroot d b) := by
  have hu := B.reflect ((d.mem_signedRoots _).mpr (.inl ha)) hb
  rw [signedReflection_eq_rootReflection d ha] at hu
  have he : d.rootReflection a (d.rootReflection a lam) = lam := by
    change (d.rootReflection a * d.rootReflection a) lam = lam
    rw [d.reflection_involution a ha]
    rfl
  have hh : Lattice.pair (d.rootReflection a lam) (signedCoroot d b) =
      Lattice.pair lam (signedCoroot d (d.rootReflection a b)) := by
    apply mul_right_cancel₀ (signedRoot_metric_pos (B.signed hu)).ne'
    rw [metric_pair_signed B.sign (B.signed hu),d.metric_invariant ha,
      metric_pair_signed B.sign (B.signed hb),← d.metric_invariant ha (d.rootReflection a lam) b,he]
  rw [← hh,d.reflection_apply,sub_pair,smul_pair]

theorem Block.odd_long (h : Compatible d W lam) (hf : B.flat)
    (hz : ¬ Even (Lattice.pair lam (d.coroot B.z))) (ha : B.long a) :
    ¬ Even (Lattice.pair lam (signedCoroot d a)) := by
  suffices ∀ {u v}, B.long u → Moved d u v → ¬ Even (Lattice.pair lam (signedCoroot d u)) →
      ¬ Even (Lattice.pair lam (signedCoroot d v)) by
    exact this B.z_long (B.long_move B.z_long ha) (by rwa [signedCoroot_of_mem_roots d B.mixed.root])
  rintro u _ hu ⟨w,hw,rfl⟩ ho
  induction hw using Submonoid.closure_induction generalizing u with
  | one => exact ho
  | mul w y _ hy hw h' => exact hw (B.long_weyl hy hu) (h' hu ho)
  | mem t ht =>
    obtain ⟨b,hb,rfl⟩ := ht
    rw [Block.reflect_pair hb hu.1]
    have he : Even (Lattice.pair lam (d.coroot b) * Lattice.pair b (signedCoroot d u)) := by
      by_cases hm : Active F W b
      · exact (h _ hb hm).mul_right _
      by_cases hi : B.inside b
      · exact (B.flat_even hf ⟨hi,hm⟩ (B.signed hu.1)).mul_left _
      have hh := metric_pair_signed B.sign (B.signed hu.1) b
      rw [d.metric_symm b u,B.outside hu.1 ((d.mem_signedRoots _).mpr (.inl hb)) hi,mul_zero] at hh
      rw [(mul_eq_zero.mp hh).resolve_right (signedRoot_metric_pos (B.signed hu.1)).ne',mul_zero]
      exact ⟨0,by simp⟩
    rw [even_iff_two_dvd] at ho he ⊢
    omega

end
end PhaseTwo.Span
