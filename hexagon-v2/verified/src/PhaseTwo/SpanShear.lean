import PhaseTwo.SpanDualLine

/-! # The adjoint shear of a short root on its component -/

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

theorem LineData.weight_bound {v : G.lie} (hv : v ∈ B.core)
    (hw : F.T.Weight b v) {i : ℕ} (hn : D.r.plus.term v i ≠ 0) :
    -(d.height D.a) ≤ d.height b + ↑i * d.height D.a ∧
      d.height b + ↑i * d.height D.a ≤ d.height D.a := by
  have h := D.peak.heights (B.core_stable.term d ((d.positive _).mp D.peak.root).1
    D.r.plus hv hw i) (D.r.plus.term_weight hw i) hn
  have he : d.height (b + (i : ℤ) • D.a) = d.height b + ↑i * d.height D.a := by
    rw [d.height_add]; exact congrArg (_ + ·) (smul_pair _ _ _)
  rwa [he] at h

theorem LineData.two {v : G.lie} (hv : v ∈ B.core)
    (hw : F.T.Weight b v) (hne : v ≠ 0) (hn : D.r.plus.term v 2 ≠ 0) : b = -D.a := by
  have h1 := D.peak.heights hv hw hne
  have h2 := D.weight_bound hv hw hn
  have hp := B.rank.1.positive _ D.peak.root
  have hz : d.height 0 = 0 := zero_pair _
  have hb : b ≠ 0 := by intro h; rw [h] at h1 h2; omega
  have hc : b + ((2 : ℕ) : ℤ) • D.a ≠ 0 := by
    intro h
    apply_fun d.height at h
    rw [d.height_add,show d.height (((2 : ℕ) : ℤ) • D.a) =
      ((2 : ℕ) : ℤ) * d.height D.a from smul_pair _ _ _] at h
    omega
  have hy := B.same_norm (B.core_support hv hw hne hb) D.peak.short
  have hk := B.same_norm (B.core_support (B.core_stable.term d ((d.positive _).mp D.peak.root).1
    D.r.plus hv hw 2) (D.r.plus.term_weight hw 2) hn hc) D.peak.short
  apply eq_neg_iff_add_eq_zero.mpr
  apply (metric_eq_zero_iff d _).mp
  rw [d.metric_add,metric_add_right,metric_add_right,d.metric_symm D.a b]
  rw [d.metric_add,d.metric_smul,metric_add_right,metric_add_right,
    metric_smul_right,metric_smul_right,d.metric_symm D.a b] at hk
  omega

theorem LineData.rank_one {v : G.lie} (hv : v ∈ B.core)
    (hw : F.T.Weight b v) (hne : v ≠ 0) :
    D.r.plus.term v 2 = D.φ v • D.e := by
  by_cases hb : b = -D.a
  · let := B.red.domain
    obtain ⟨rank,hd⟩ := root_structure K G B.red F d
    rw [hb] at hw
    have hf : D.f ≠ 0 := fun h => one_ne_zero (D.φ_f.symm.trans (by rw [h,map_zero]))
    obtain ⟨c,rfl⟩ := rank.spans (neg_ne_zero.mpr ((d.positive _).mp D.peak.root).1)
      D.f_weight hf hw
    have hs : D.r.plus.term D.f 2 = D.e :=
      (CharTwo.Extension.FixedVectorOrbit.root_plus_term_two_minus rank.support hd rank
        D.r D.peak.root).1
    rw [map_smul,D.φ_f,smul_eq_mul,mul_one,← hs]
    apply Subtype.ext
    apply Dual.ext
    intro f
    change (D.r.plus.term (c • D.f) 2).val.lin f = c • (D.r.plus.term D.f 2).val.lin f
    rw [Parameter.term_apply,Parameter.term_apply,← AddMonoidAlgebra.coeff_smul_apply]
    have hser : D.r.plus.series (c • D.f) f = c • D.r.plus.series D.f f := by
      apply Polynomial.funext
      intro t
      rw [eval_smul,Parameter.series_eval,Parameter.series_eval,map_smul]
      rfl
    rw [hser]
  have he : D.r.plus.term v 2 = 0 := by_contra fun hn => hb (D.two hv hw hne hn)
  rw [LineData.φ,LinearMap.comp_apply,d.weightProj_other (Ne.symm hb) hw,map_zero,zero_smul,he]

theorem LineData.shear_weight {v : G.lie} (hv : v ∈ B.core)
    (hw : F.T.Weight b v) (hne : v ≠ 0) (t : K) :
    localAd (D.r.plus.u t) v = v + t • G.model.ad D.e v + t^2 • (D.φ v • D.e) := by
  have hhi : ∀ i : ℕ, 2 < i → D.r.plus.term v i = 0 := by
    intro i hi
    by_contra hn
    have h1 := D.peak.heights hv hw hne
    have h2 := D.weight_bound hv hw hn
    have hp := B.rank.1.positive _ D.peak.root
    have hi' : (2:ℤ) < i := by omega
    nlinarith
  rw [CharTwo.Extension.FixedVector.parameter_expansion_exact D.r.plus v 2 hhi,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_smul,
    pow_one,Parameter.term_zero,Parameter.term_one,G.model.ad_symm v,D.rank_one hv hw hne]
  rfl

theorem LineData.shear {v : G.lie} (hv : v ∈ B.core) (t : K) :
    localAd (D.r.plus.u t) v = v + t • G.model.ad D.e v + t^2 • (D.φ v • D.e) := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,Finset.sum_smul,
    Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : d.adSplit.proj i v = 0
  · simp only [h,map_zero,zero_smul,smul_zero,add_zero]
  exact D.shear_weight (d.adSplit.proj_mem (S := B.core)
    (fun g _ _ hk => B.core_stable g hk) hv i) (d.weightProj_weight i v) h t

end
end PhaseTwo.Span
