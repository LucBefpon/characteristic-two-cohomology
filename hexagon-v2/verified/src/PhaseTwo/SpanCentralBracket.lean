import PhaseTwo.SpanSparse

/-! # Commutators in the short-root module take values in a central line -/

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


variable {B : Block d W} (D : LineData B)

def LineData.η := (F.T.dChar D.a).comp (d.weightProj 0)

theorem LineData.bracket_weight (h : B.sparse) {v : G.lie} (hv : v ∈ B.core)
    (hw : F.T.Weight b v) (hn : v ≠ 0) :
    G.model.ad D.e v = D.φ v • D.h + D.η v • D.e := by
  have ha := d.signedRoot_ne ⟨D.a,B.signed D.peak.short.1⟩
  by_cases hz : b = 0
  · rw [hz] at hw
    let := B.red.domain
    obtain ⟨rank,_⟩ := root_structure K G B.red F d
    rw [G.model.ad_symm,F.T.tangent_ad (rank.central _ hw) D.e_weight,LineData.φ,
      LinearMap.comp_apply,d.weightProj_other (neg_ne_zero.mpr ha) hw,map_zero,zero_smul,zero_add,
      LineData.η,LinearMap.comp_apply,d.weightProj_same hw]
  rw [LineData.η,LinearMap.comp_apply,d.weightProj_other (Ne.symm hz) hw,map_zero,zero_smul,add_zero]
  by_cases hf : b = -D.a
  · rw [hf] at hw
    have he := D.φ_proj v
    rw [d.weightProj_same hw] at he
    conv_lhs => rw [he,map_smul,D.bracket]
  have hb := B.core_support hv hw hn hz
  have hm : 0 ≤ d.metric b D.a := by
    by_cases he : b = D.a
    · rw [he]; exact (signedRoot_metric_pos (B.signed D.peak.short.1)).le
    exact (h hb D.peak.short he hf).ge
  rw [LineData.φ,LinearMap.comp_apply,d.weightProj_other (Ne.symm hf) hw,map_zero,zero_smul,
    G.model.ad_symm]
  exact B.bracket_zero D.peak.short.1 hb hm hw D.r.plus

theorem LineData.bracket_core (h : B.sparse) {v : G.lie} (hv : v ∈ B.core) :
    G.model.ad D.e v = D.φ v • D.h + D.η v • D.e := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,Finset.sum_smul,Finset.sum_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hz : d.adSplit.proj b v = 0
  · simp only [hz,map_zero,zero_smul,add_zero]
  exact D.bracket_weight h (d.adSplit.proj_mem (S := B.core)
    (fun g _ _ hk => B.core_stable g hk) hv b) (d.weightProj_weight b v) hz

theorem LineData.bracket_U (h : B.sparse) (i : G.Point K) :
    G.model.ad D.e (D.U i) = D.φ (D.U i) • D.h := by
  rw [D.bracket_core h (D.U_mem i)]
  apply add_eq_left.mpr
  have hh := congrArg (localAd i) (D.bracket_core h (D.U_mem i⁻¹))
  rw [← AffineGroup.localAd_ad,LineData.U,← localAd_mul,mul_inv_cancel,localAd_one,
    G.model.ad_symm,map_add,map_smul,map_smul,D.h_fixed h,← D.symm] at hh
  change G.model.ad D.e (D.U i) = D.φ (D.U i) • D.h + D.η (D.U i⁻¹) • D.U i at hh
  rw [D.bracket_core h (D.U_mem i)] at hh
  have he := add_left_cancel hh
  by_cases hz : D.η (D.U i⁻¹) = 0
  · rw [he,hz,zero_smul]
  have hp : D.U i = (D.η (D.U i⁻¹))⁻¹ • (D.η (D.U i) • D.e) := by
    rw [he,inv_smul_smul₀ hz]
  have h0 : D.η D.e = 0 := by
    rw [LineData.η,LinearMap.comp_apply,d.weightProj_other
      (Ne.symm (d.signedRoot_ne ⟨D.a,B.signed D.peak.short.1⟩)) D.e_weight,map_zero]
  rw [hp,map_smul,map_smul,h0,smul_zero,smul_zero,zero_smul]

theorem LineData.commutator (h : B.sparse) (i j : G.Point K) :
    G.model.ad (D.U i) (D.U j) = D.L i (D.U j) • D.h := by
  have he := congrArg (localAd i) (D.bracket_U h (i⁻¹*j))
  rw [← AffineGroup.localAd_ad,LineData.U,← localAd_mul,mul_inv_cancel_left,map_smul,
    D.h_fixed h,localAd_mul] at he
  exact he

theorem LineData.pure_shear (h : B.sparse) (g i : G.Point K) (t : K) :
    localAd (g*D.r.plus.u t*g⁻¹) (D.U i) =
      D.U i + t • (D.L g (D.U i) • D.h) + t^2 • (D.L g (D.U i) • D.U g) := by
  have he := D.translate g i t
  rw [G.model.ad_symm (t • D.U g),map_smul,G.model.ad_symm (D.U i),
    D.commutator h,map_smul,D.symmetric i g,smul_eq_mul,smul_smul (t * D.L g (D.U i)) t,mul_right_comm t _ t,
    ← pow_two,← smul_smul] at he
  rw [eq_add_of_sub_eq he,add_comm _ (D.U i),add_assoc]

end
end PhaseTwo.Span
