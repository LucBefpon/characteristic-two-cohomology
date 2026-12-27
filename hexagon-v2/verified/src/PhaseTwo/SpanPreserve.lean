import PhaseTwo.SpanLongString
import PhaseTwo.SpanQuadratic

/-! # Preservation of the quadratic refinement by the remaining generators -/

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

theorem Block.fixed_long_torus (ha : B.long a) (q : F.Parameter a) (t : K)
    {v : G.lie} (hv : v ∈ B.core) (hw : F.T.Weight 0 v) : localAd (q.u t) v = v := by
  let := B.red.domain
  obtain ⟨rank,_⟩ := root_structure K G B.red F d
  have hm : G.model.ad v q.vector = 0 := by
    by_contra hn
    apply ha.2
    exact ⟨_,B.stable.term_one d (d.signedRoot_ne ⟨a,B.signed ha.1⟩) q hv.1 hw,hn,
      by simpa only [zero_add] using hw.ad q.vector_weight⟩
  have ht := rank.central _ hw
  rw [torus_shift B.rank.1 B.rank.2 (B.signed ha.1) q t ht,← F.T.tangent_ad ht q.vector_weight,hm,
    smul_zero,add_zero]

theorem Block.long_preserves_weight (ha : B.long a) (hs : SimpleSign d a)
    (q : F.Parameter a) (t : K) {v : G.lie} (hv : v ∈ B.core) (hw : F.T.Weight b v) :
    up d (localAd (q.u t) v) = localAd (q.u t) (up d v) ∧
      d.weightProj 0 (localAd (q.u t) v) = d.weightProj 0 v := by
  by_cases hz : v = 0
  · simp only [hz,map_zero,and_self]
  by_cases hb : b = 0
  · rw [hb] at hw
    rw [B.fixed_long_torus ha q t hv hw,up_not (fun h => ((d.positive _).mp h).1 rfl) hw,map_zero]
    exact ⟨rfl,rfl⟩
  have h := B.core_support hv hw hz hb
  by_cases he : G.model.ad v q.vector = 0
  · have hf : localAd (q.u t) v = v := by rw [B.long_action ha h hw,he,smul_zero,add_zero]
    rw [hf]
    by_cases hr : b ∈ d.roots
    · rw [up_pos hr hw,hf]
      exact ⟨rfl,rfl⟩
    rw [up_not hr hw,map_zero]
    exact ⟨rfl,rfl⟩
  have hk := B.long_step_weight ha h hw q he
  constructor
  · rw [B.long_action ha h hw,map_add,map_smul]
    by_cases hr : b ∈ d.roots
    · rw [up_pos hr hw,up_pos (B.long_simple ha hs h hr) hk,B.long_action ha h hw]
    rw [up_not hr hw,up_not (B.long_simple_neg ha hs h hr) hk,map_zero,smul_zero,add_zero]
  have hn := d.signedRoot_ne ⟨_,B.signed (B.reflect_short (B.signed ha.1) h).1⟩
  rw [B.long_action ha h hw,map_add,map_smul,d.weightProj_other (Ne.symm hn) hk,smul_zero,add_zero]

theorem Block.passive (hs : SimpleSign d a) (hr : a ∈ d.signedRoots) (ha : ¬ B.short a)
    (q : F.Parameter a) (t : K) {v : G.lie} (hv : v ∈ B.core) :
    up d (localAd (q.u t) v) = localAd (q.u t) (up d v) ∧
      d.weightProj 0 (localAd (q.u t) v) = d.weightProj 0 v := by
  by_cases hi : B.inside a
  · have hl : B.long a := ⟨hi,fun h => ha ⟨hi,h⟩⟩
    have H (b) := B.long_preserves_weight hl hs q t
      (d.adSplit.proj_mem (S := B.core) (fun g _ _ hk => B.core_stable g hk) hv b)
      (d.weightProj_weight b v)
    rw [← d.adSplit.sum_proj v]
    simp only [map_sum]
    exact ⟨Finset.sum_congr rfl fun b _ => (H b).1,Finset.sum_congr rfl fun b _ => (H b).2⟩
  rw [hv.2 _ hr hi,(up_mem d B.core_stable hv).2 _ hr hi]
  exact ⟨rfl,rfl⟩

theorem LineData.Q_passive (D : LineData B) (hs : SimpleSign d a) (hr : a ∈ d.signedRoots)
    (ha : ¬ B.short a) (q : F.Parameter a) (t : K) (g : G.Point K) :
    D.Q (q.u t*g) = D.Q g := by
  rw [LineData.Q,D.L_mul,D.U_mul,(B.passive hs hr ha q t (D.U_mem g)).1,← localAd_mul,
    inv_mul_cancel,localAd_one]
  rfl

end
end PhaseTwo.Span
