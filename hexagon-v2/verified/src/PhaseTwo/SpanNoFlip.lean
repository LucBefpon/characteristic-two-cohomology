import PhaseTwo.SpanAlternating

/-! # A strongly orthogonal cascade of short roots never reverses a long axis -/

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

theorem Block.two_shorts (ha : B.long a) (hb : B.short b) (hc : B.short c)
    (hu : d.metric b a = d.metric b b) (hv : d.metric c a = d.metric c c)
    (ho : d.metric b c = 0) : a = b+c := by
  apply sub_eq_zero.mp
  apply (metric_eq_zero_iff d _).mp
  have hm := (B.long_norm ha).symm.trans (B.short_norm hb)
  have ht := B.same_norm hb hc
  rw [d.metric_sub,metric_sub_right,d.metric_symm a (b+c),metric_sub_right,
    d.metric_add b c a,hu,hv,d.metric_add b c (b+c),metric_add_right,metric_add_right,
    ho,d.metric_symm c b,ho]
  omega

variable {red : G.Reductive} (P : Packet red d x) {C : Block d (orbitSpan x.val)}

theorem Packet.touch (ha : C.long a) (hb : b ∈ P.C) (he : Lattice.pair a (d.coroot b) ≠ 0) :
    C.short b ∧ d.metric a b ≠ 0 := by
  have hr := P.cascade.sub hb
  have hs := (d.mem_signedRoots _).mpr (.inl hr)
  have hn : d.metric a b ≠ 0 := by
    have h := metric_pair_signed C.sign hs a
    rw [signedCoroot_of_mem_roots d hr] at h
    intro hu
    exact mul_ne_zero he (signedRoot_metric_pos hs).ne' (by rw [h,hu,mul_zero])
  exact ⟨⟨C.member ha.1 hs hn,P.active hb⟩,hn⟩

theorem Packet.orient (ha : C.long a) (hb : b ∈ P.C) (he : Lattice.pair a (d.coroot b) ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ C.short (m • b) ∧ d.metric (m • b) a = d.metric (m • b) (m • b) := by
  obtain ⟨hs,hn⟩ := P.touch ha hb he
  rcases C.positive_touch hs ha hn with h|h
  · exact ⟨1,one_ne_zero,by rw [one_smul]; exact hs,by rw [one_smul,h]⟩
  exact ⟨-1,by decide,by rw [neg_smul,one_smul]; exact C.short_neg hs,
    by rw [neg_smul,one_smul,d.metric_neg,h,d.metric_neg,metric_neg_right]⟩

theorem Packet.unique_touch (ha : C.long a) (hb : b ∈ P.C) (he : Lattice.pair a (d.coroot b) ≠ 0)
    (hc : c ∈ P.C) (hne : c ≠ b) : Lattice.pair a (d.coroot c) = 0 := by
  by_contra hn
  obtain ⟨m,hm,hu,h⟩ := P.orient ha hb he
  obtain ⟨n,h₀,hv,h'⟩ := P.orient ha hc hn
  have ho := (orthogonal_metric (P.cascade.sub hc) b).mp (P.cascade.orth _ hb _ hc hne.symm)
  have hq := C.two_shorts ha hu hv h h'
    (by rw [d.metric_smul,metric_smul_right,ho,mul_zero,mul_zero])
  apply (P.cascade.no_mix C.sign C.rank.2 hb hc hne.symm hm h₀).2
  rw [← hq]
  exact C.signed ha.1

theorem Packet.no_flip (ha : C.long a) : P.w a ≠ -a := by
  intro h
  have he := P.cascade.expand a
  rw [h,sub_neg_eq_add] at he
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ P.C, Lattice.pair a (d.coroot b) ≠ 0 := by
    by_contra! hz
    rw [Finset.sum_eq_zero (fun b hb => by rw [hz b hb,zero_smul])] at he
    exact d.signedRoot_ne ⟨a,C.signed ha.1⟩
      ((smul_eq_zero.mp (show (2 : ℤ) • a = 0 by rw [two_smul,he])).resolve_left (by decide))
  rw [Finset.sum_eq_single_of_mem b hb (fun c hc hn => by rw [P.unique_touch ha hb hne hc hn,
    zero_smul])] at he
  have hq := congrArg (fun x => Lattice.pair x (signedCoroot d a)) he
  obtain ⟨hs,hx⟩ := P.touch ha hb hne
  have hm := C.mixed_pair hs ha
  rw [signedCoroot_of_mem_roots d (P.cascade.sub hb)] at hm
  simp only [add_pair,smul_pair,pair_signedCoroot_self C.sign (C.signed ha.1),hm] at hq
  rcases C.signed_touch hs ha (by rw [d.metric_symm]; exact hx) with h'|h' <;>
    rw [h'] at hq <;> norm_num at hq

end
end PhaseTwo.Span
