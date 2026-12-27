import PhaseTwo.SpanCentralBracket

/-! # Normalized conjugation on a transported weight line -/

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


variable {B : Block d W} {g : G.Point K} {w : Module.End ℤ F.P}

theorem transport_proj (hw : w ∈ d.reflections) (hg : F.Implements g w) (a : F.P)
    (v : G.lie) : d.weightProj (w a) (localAd g v) = localAd g (d.weightProj a v) := by
  rw [← d.adSplit.sum_proj v,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let y := d.weightProj b v
  change d.weightProj (w a) (localAd g y) = localAd g (d.weightProj a y)
  have hy : F.T.Weight b y := d.weightProj_weight _ _
  by_cases hb : a = b
  · rw [hb,d.weightProj_same hy,d.weightProj_same (hg.adjoint hy)]
  have hne : w a ≠ w b := by
    intro h
    apply hb
    apply sub_eq_zero.mp
    apply (metric_eq_zero_iff d _).mp
    rw [← weyl_metric hw,map_sub,h,sub_self]
    exact (metric_eq_zero_iff d _).mpr rfl
  rw [d.weightProj_other hb hy,map_zero,d.weightProj_other hne (hg.adjoint hy)]

theorem transport_weight (hw : w ∈ d.reflections) (hg : F.Implements g w)
    {v : G.lie} (hv : F.T.Weight (w a) v) : F.T.Weight a (localAd g⁻¹ v) := by
  have he := transport_proj hw hg a (localAd g⁻¹ v)
  rw [← localAd_mul,mul_inv_cancel,localAd_one,d.weightProj_same hv] at he
  have h := congrArg (localAd g⁻¹) he
  rw [← localAd_mul,inv_mul_cancel,localAd_one] at h
  exact h.symm ▸ d.weightProj_weight a (localAd g⁻¹ v)

open CharTwo.Extension.Rigidity

omit [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem Moved.normalized (h : Moved d a b) (p : d.RootGroups) (q : F.Parameter a) :
    ∃ w ∈ d.reflections, w a = b ∧ ∃ g : G.Point K, F.Implements g w ∧
      ∃ q' : F.Parameter b, ∀ t, g * q.u t * g⁻¹ = q'.u t := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨w,hw,rfl,?_⟩
  induction hw using Submonoid.closure_induction generalizing a with
  | mem s hs =>
    obtain ⟨c,hc,rfl⟩ := hs
    let r := p.root c hc
    let u := Parameter.conjBy q r.n (d.rootReflection c) r.implements (Root.n_sq r) rfl
    exact ⟨r.n,r.implements,u,by intro t; rw [r.inv]; rfl⟩
  | one => exact ⟨1,Implements.one,q,fun t => by simp⟩
  | mul u v _ _ hu hv =>
    obtain ⟨g,hg,k,hk⟩ := hv q
    obtain ⟨y,hy,l,hl⟩ := hu k
    refine ⟨y*g,hy.mul hg,l,fun t => ?_⟩
    rw [← hl,← hk,mul_inv_rev]
    group

structure Axis (D : LineData B) (a : F.P) (i : G.Point K) : Prop where
  pos : F.T.Weight a (D.U i)
  neg : ∀ v, D.L i v = D.L i (d.weightProj (-a) v)
  toral : ∀ v ∈ subgroupLie F.T.τ.range, localAd i⁻¹ v ∈ subgroupLie F.T.τ.range

theorem LineData.axis (D : LineData B) (ha : B.short a) (q : F.Parameter a) :
    ∃ i, Axis D a i ∧ ∃ c : K, ∀ t, q.u t = i * D.r.plus.u (c*t) * i⁻¹ := by
  let := B.red.domain
  obtain ⟨rank,hd⟩ := root_structure K G B.red F d
  obtain ⟨w,hw,he,g,hg,q',hq⟩ := (B.short_move ha D.peak.short).normalized
    (rank.rootGroups hd) q
  obtain ⟨c,hc⟩ := Parameter.unique_up_to_scale rank.support hd rank (B.signed D.peak.short.1)
    q' D.r.plus D.plus
  refine ⟨g⁻¹,⟨?_,?_,?_⟩,c,?_⟩
  · exact transport_weight hw hg (a := a) (he.symm ▸ D.e_weight)
  · intro v
    rw [LineData.L,LinearMap.comp_apply,LinearMap.comp_apply,inv_inv,LineData.φ,
      LinearMap.comp_apply,LinearMap.comp_apply,← he,← map_neg,transport_proj hw hg,
      transport_proj hw hg,d.weightProj_same (d.weightProj_weight _ _)]
  · intro v hv
    rw [inv_inv]
    apply rank.central
    simpa only [map_zero] using hg.adjoint (F.T.tangent_weight_zero hv)
  intro t
  rw [← hc,← hq,inv_inv]
  group

end
end PhaseTwo.Span
