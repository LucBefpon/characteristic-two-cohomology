import PhaseTwo.SpanPacket
import PhaseTwo.ACInduction

/-! # The part of an adjoint module supported on a single component -/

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


variable (B : Block d W) {c : F.P}
include B

theorem Block.no_mix (ha : B.inside a) (hb : b ∈ d.signedRoots) (ho : ¬ B.inside b)
    {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) {v : G.lie}
    (hw : F.T.Weight (m • a + n • b) v) : v = 0 := by
  have h₁ : d.metric (m • a + n • b) a ≠ 0 := by
    rw [d.metric_add,d.metric_smul,d.metric_smul,d.metric_symm b a,B.outside ha hb ho,
      mul_zero,add_zero]
    exact mul_ne_zero hm (signedRoot_metric_pos (B.signed ha)).ne'
  have h₂ : d.metric (m • a + n • b) b ≠ 0 := by
    rw [d.metric_add,d.metric_smul,d.metric_smul,B.outside ha hb ho,mul_zero,zero_add]
    exact mul_ne_zero hn (signedRoot_metric_pos hb).ne'
  have hne : m • a + n • b ≠ 0 := fun e => h₁ (by rw [e,d.metric_zero])
  by_contra hv
  have hroot := (d.signed_roots B.red _).mpr ⟨hne,v,hv,hw⟩
  rw [d.metric_symm] at h₁
  exact h₂ (B.outside (B.member ha hroot h₁) hb ho)

theorem Block.commutes (ha : B.inside a) (hb : b ∈ d.signedRoots) (ho : ¬ B.inside b)
    (p : F.Parameter a) (q : F.Parameter b) (u t : K) : Commute (p.u u) (q.u t) :=
  p.commutes q (fun i j hi hj _ hw => B.no_mix ha hb ho (by omega) (by omega) hw) u t

theorem Block.fixed (ha : B.inside a) (hb : b ∈ d.signedRoots) (ho : ¬ B.inside b)
    (q : F.Parameter b) (t : K) {v : G.lie} (hw : F.T.Weight a v) :
    localAd (q.u t) v = v := by
  apply q.fixed_of_terms
  intro i hi
  have h := q.term_weight hw i
  exact B.no_mix ha hb ho (m := 1) one_ne_zero (n := i) (by omega) (by rw [one_smul]; exact h)

def exteriorFixed (d : F.Data) (S : F.P → Prop) : Submodule K G.lie where
  carrier := {v | ∀ (b : F.P), b ∈ d.signedRoots → ¬ S b → ∀ (q : F.Parameter b) (t : K),
      localAd (q.u t) v = v}
  zero_mem' := fun _ _ _ _ _ => map_zero _
  add_mem' := fun hv hw b hb ho q t => by rw [map_add,hv b hb ho,hw b hb ho]
  smul_mem' := fun r _ hv b hb ho q t => by rw [map_smul,hv b hb ho]

def Block.core := W ⊓ exteriorFixed d B.inside

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Block.core_torus (t : TorusPoints K F.rank) {v : G.lie} (hv : v ∈ B.core) :
    localAd (F.T.τ t) v ∈ B.core := by
  refine ⟨B.stable _ hv.1,?_⟩
  intro b hb ho q r
  have he : q.u r * F.T.τ t = F.T.τ t * q.u ((character b t⁻¹ : K) * r) := by
    rw [← q.scales,map_inv,inv_inv,← mul_assoc,mul_inv_cancel_left]
  rw [← localAd_mul,he,localAd_mul,hv.2 b hb ho q]

theorem Block.core_root (ha : a ∈ d.signedRoots) (p : F.Parameter a) (u : K)
    {v : G.lie} (hv : v ∈ B.core) : localAd (p.u u) v ∈ B.core := by
  by_cases hi : B.inside a
  · refine ⟨B.stable _ hv.1,?_⟩
    intro b hb ho q r
    rw [← localAd_mul,(B.commutes hi hb ho p q u r).symm.eq,localAd_mul,hv.2 b hb ho q]
  rw [hv.2 a ha hi p]
  exact hv

theorem Block.core_stable : Stable G B.core := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  intro g v hv
  apply by_simple B.red (rank.rootGroups hd) (fun g => localAd g v ∈ B.core) _ _ _ g
  · rwa [localAd_one]
  · intro t h h'
    rw [localAd_mul]
    exact B.core_torus _ h'
  intro i r k hk
  rw [localAd_mul,localAd_mul]
  have hi := (d.mem_signedRoots i.val).mpr (.inl (node_root i))
  exact ⟨B.core_root hi _ _ hk,B.core_root (signed_neg hi) _ _ hk⟩

theorem Block.core_short (h : B.short a) {v : G.lie} (hw : F.T.Weight a v) :
    v ∈ B.core := by
  have hn : a ≠ 0 := d.signedRoot_ne ⟨a,B.signed h.1⟩
  exact ⟨h.2.mem B.red d hn hw,fun _ hb ho q t => B.fixed h.1 hb ho q t hw⟩

theorem Block.core_support {v : G.lie} (hv : v ∈ B.core) (hw : F.T.Weight a v)
    (hne : v ≠ 0) (ha : a ≠ 0) : B.short a := by
  refine ⟨?_,⟨_,hv.1,hne,hw⟩⟩
  have hr := (d.signed_roots B.red a).mpr ⟨ha,_,hne,hw⟩
  by_contra ho
  have he {u : F.P} (hu : u ∈ d.roots) (hn : ¬ B.inside u) (w : F.T.Weight u v) :
      False := by
    let := B.red.domain
    obtain ⟨rank,hd⟩ := root_structure K G B.red F d
    let r := (rank.rootGroups hd).root u hu
    have hs := (d.mem_signedRoots u).mpr (.inl hu)
    have h₁ := hv.2 u hs hn r.plus 1
    have h₂ := hv.2 (-u) (signed_neg hs) (fun h => hn (by simpa only [neg_neg] using B.neg h))
      r.minus 1
    have h₃ := r.implements.adjoint w
    rw [r.representative,localAd_mul,localAd_mul,h₁,h₂,h₁,d.reflection_neg _ hu] at h₃
    exact B.sign.asymmetric hu ((w.unique h₃ hne) ▸ hu)
  rcases (d.mem_signedRoots a).mp hr with hp|hn
  · exact he hp ho hw
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  let r := (rank.rootGroups hd).root (-a) hn
  have h₁ := hv.2 (-a) (signed_neg hr) (fun h => ho (by simpa only [neg_neg] using B.neg h)) r.plus 1
  have h₂' : localAd (r.minus.u 1) v = v := hv.2 _ (signed_neg (signed_neg hr))
    (by simpa only [neg_neg] using ho) r.minus 1
  have h₃ := r.implements.adjoint hw
  have ht : d.rootReflection (-a) a = -a := by
    have k := d.reflection_neg _ hn
    rw [map_neg,neg_neg] at k
    exact neg_eq_iff_eq_neg.mp k
  rw [r.representative,localAd_mul,localAd_mul,h₁,h₂',h₁,ht] at h₃
  exact he hn (fun h => ho (by simpa only [neg_neg] using B.neg h)) h₃

end
end PhaseTwo.Span
