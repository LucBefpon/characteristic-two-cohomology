import PhaseTwo.SpanNonflat

/-! # The subspace fixed by roots outside a selected component -/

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

variable (B : Block d W)
include B

def Block.total := exteriorFixed d B.inside

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem Block.total_torus (t : TorusPoints K F.rank) {v : G.lie} (hv : v ∈ B.total) :
    localAd (F.T.τ t) v ∈ B.total := by
  intro b hb ho q r
  have he : q.u r * F.T.τ t = F.T.τ t * q.u ((character b t⁻¹ : K) * r) := by
    rw [← q.scales,map_inv,inv_inv,← mul_assoc,mul_inv_cancel_left]
  rw [← localAd_mul,he,localAd_mul,hv b hb ho q]

theorem Block.total_root (ha : a ∈ d.signedRoots) (p : F.Parameter a) (u : K)
    {v : G.lie} (hv : v ∈ B.total) : localAd (p.u u) v ∈ B.total := by
  by_cases hi : B.inside a
  · intro b hb ho q r
    rw [← localAd_mul,(B.commutes hi hb ho p q u r).symm.eq,localAd_mul,hv b hb ho q]
  rw [hv a ha hi p]
  exact hv

theorem Block.total_stable : Stable G B.total := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  intro g v hv
  apply by_simple B.red (rank.rootGroups hd) (fun g => localAd g v ∈ B.total) _ _ _ g
  · rwa [localAd_one]
  · intro t h h'
    rw [localAd_mul]
    exact B.total_torus _ h'
  intro i r k hk
  rw [localAd_mul,localAd_mul]
  have hi := (d.mem_signedRoots i.val).mpr (.inl (node_root i))
  exact ⟨B.total_root hi _ _ hk,B.total_root (signed_neg hi) _ _ hk⟩

theorem Block.total_line (h : B.inside a) {v : G.lie} (hw : F.T.Weight a v) :
    v ∈ B.total := by
  exact fun _ hb ho q t => B.fixed h hb ho q t hw

theorem Block.total_support {v : G.lie} (hv : v ∈ B.total) (hw : F.T.Weight a v)
    (hne : v ≠ 0) (ha : a ≠ 0) : B.inside a := by
  have hr := (d.signed_roots B.red a).mpr ⟨ha,_,hne,hw⟩
  by_contra ho
  have he {u : F.P} (hu : u ∈ d.roots) (hn : ¬ B.inside u) (w : F.T.Weight u v) :
      False := by
    let := B.red.domain
    obtain ⟨rank,hd⟩ := root_structure K G B.red F d
    let r := (rank.rootGroups hd).root u hu
    have hs := (d.mem_signedRoots u).mpr (.inl hu)
    have h₁ := hv u hs hn r.plus 1
    have h₂ := hv (-u) (signed_neg hs) (fun h => hn (by simpa only [neg_neg] using B.neg h))
      r.minus 1
    have h₃ := r.implements.adjoint w
    rw [r.representative,localAd_mul,localAd_mul,h₁,h₂,h₁,d.reflection_neg _ hu] at h₃
    exact B.sign.asymmetric hu ((w.unique h₃ hne) ▸ hu)
  rcases (d.mem_signedRoots a).mp hr with hp|hn
  · exact he hp ho hw
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  let r := (rank.rootGroups hd).root (-a) hn
  have h₁ := hv (-a) (signed_neg hr) (fun h => ho (by simpa only [neg_neg] using B.neg h)) r.plus 1
  have h₂' : localAd (r.minus.u 1) v = v := hv _ (signed_neg (signed_neg hr))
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
