import PhaseTwo.SpanLog

/-! # Logarithmic differentials for the long-root matrix -/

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

theorem Block.flat_no_step (hf : B.flat) (ha : B.long a) (hb : b ∈ d.signedRoots) :
    ¬ B.long (a+b) := by
  intro h
  have hi : B.inside b := by
    apply B.span_inside hb
    simpa only [add_sub_cancel_left] using
      Submodule.sub_mem _ (B.inside_span h.1) (B.inside_span ha.1)
  have hn := d.signedRoot_ne ⟨b,hb⟩
  have hne : a ≠ a+b := fun he => hn (add_eq_left.mp he.symm)
  have hu := B.long_norm ha
  have hv := B.long_norm h
  have hp := signedRoot_metric_pos (B.signed ha.1)
  have hk : d.metric b b ≤ d.metric a a := by
    by_cases hs : Active F W b
    · have hh := B.short_norm ⟨hi,hs⟩
      omega
    exact le_of_eq ((B.long_norm ⟨hi,hs⟩).symm.trans hu)
  have hm : d.metric b b = d.metric (a+b) (a+b) - 2*d.metric a (a+b) + d.metric a a := by
    rw [d.metric_add,metric_add_right,metric_add_right,d.metric_symm b a]
    ring
  by_cases he : a = -(a+b)
  · have hx : a+b = -a := (neg_eq_iff_eq_neg.mpr he).symm
    rw [hx,metric_neg_right,d.metric_neg,metric_neg_right] at hm
    omega
  rw [hf ha h hne he] at hm
  omega

theorem Block.flat_congr (hf : B.flat) (ha : B.long a) (hb : B.long b) :
    ∃ c : F.P, b = a + (c+c) := by
  obtain ⟨w,hw,rfl⟩ := B.long_move ha hb
  clear hb
  induction hw using Submonoid.closure_induction generalizing a with
  | one => exact ⟨0,by simp⟩
  | mem t ht =>
    obtain ⟨u,hu,rfl⟩ := ht
    have h := B.flat_even hf ha ((d.mem_signedRoots _).mpr (.inl hu))
    rw [signedCoroot_of_mem_roots d hu] at h
    obtain ⟨c,hc⟩ := h
    exact ⟨-(c • u),by rw [d.reflection_apply,hc,add_smul,sub_eq_add_neg,neg_add]⟩
  | mul u v _ hv hu h =>
    obtain ⟨r,hr⟩ := h ha
    obtain ⟨s,hs⟩ := hu (B.long_weyl hv ha)
    refine ⟨r+s,?_⟩
    change u (v a) = _
    rw [hs,hr]
    abel

variable (D : LongData B)

theorem LongData.right {j : G.Point K} (hj : F.T.Weight a (D.U j)) (i : G.Point K) :
    Eigen F a (D.coefficient i j) := by
  intro t
  apply G.separating_of_smooth B.red.smooth
  intro g
  rw [← G.regular_apply,G.regular_right,G.regular_apply,map_smul,D.eval,D.eval,mul_assoc,LongData.pair,
    D.U_mul g,D.U_mul _ j,hj,map_smul,map_smul,LongData.pair,D.U_mul g j]

theorem LongData.left (i j g : G.Point K) :
    G.regularL g⁻¹ (D.coefficient i j) = D.coefficient (g⁻¹*i) j := by
  apply G.separating_of_smooth B.red.smooth
  intro y
  rw [← G.regular_apply,G.regular_left,G.regular_apply,inv_inv,D.eval,D.eval,D.move_pair,inv_inv,mul_assoc]

theorem LongData.log (hf : B.flat) (ha : B.long a) {j : G.Point K} (hj : F.T.Weight a (D.U j))
    (i : G.Point K) : LogWeight d a (D.coefficient i j) := by
  refine ⟨D.right hj i,fun b hb q => ?_⟩
  have sep := G.separating_of_smooth B.red.smooth
  apply sep
  intro g
  rw [map_zero,← G.regular_apply,value sep,D.left]
  have he := matrix_root (D.U j) (D.L (g⁻¹*i)) q
  rw [matrix,map_sub,vanish_scalar,sub_zero,G.model.ad_symm] at he
  rw [LongData.coefficient,he]
  have hn := d.signedRoot_ne ⟨b,hb⟩
  apply D.annihilate hf _ ((involution_stable G).term_one d hn q (D.null j) hj)
    (B.total_stable.term_one d hn q (D.U_mem j) hj)
  intro c hc
  apply d.weightProj_other _ (hj.ad q.vector_weight)
  intro hh
  exact B.flat_no_step hf ha hb (hh ▸ hc)

end
end PhaseTwo.Span
