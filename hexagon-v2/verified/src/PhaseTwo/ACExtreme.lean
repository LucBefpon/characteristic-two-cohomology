import PhaseTwo.ACSmall

/-! # The metric bound for regular sections and extremal coordinates -/

namespace CharTwo.PhaseTwo.AC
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


variable {μ : F.P} {f : A}

structure SectionWeight (d : F.Data) (lam μ : F.P) (f : A) : Prop where
  section_mem : f ∈ d.inducedSpace lam
  eig : f ∈ d.weights.eig G.regularL μ

structure Extreme (d : F.Data) (lam μ : F.P) (f : A)
    : Prop extends SectionWeight d lam μ f where
  norm : d.metric μ μ = d.metric lam lam

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem weyl_norm {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) (x : F.P) :
    d.metric (w x) (w x) = d.metric x x := by
  induction hw using Submonoid.closure_induction generalizing x with
  | mem s hs =>
    obtain ⟨a, ha, rfl⟩ := hs
    exact d.metric_invariant ha x x
  | one => rfl
  | mul u v _ _ ihu ihv =>
    change d.metric (u (v x)) (u (v x)) = d.metric x x
    rw [ihu, ihv]

theorem SectionWeight.lower (h : SectionWeight d lam μ f) (red : G.Reductive) (hf : f ≠ 0) :
    lam - μ ∈ AddSubmonoid.closure (d.roots : Set F.P) := by
  let := red.domain
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have hh : p.RootSpaces := rank.spaces hr
  have hne : p.upperChart f ≠ 0 := fun hz => hf (hh.chart_detect rank.central h.section_mem hz)
  obtain ⟨u, hu⟩ := MvPolynomial.support_nonempty.mpr hne
  have hcov : Polar.Covariant (fun i : ↥d.roots => i.val) (lam - μ) (p.upperChart f) :=
    p.upper_homogeneous h.section_mem h.eig
  have hwt : Polar.weight (fun i : ↥d.roots => i.val) u = lam - μ := hcov.support hu
  rw [← hwt]
  unfold Polar.weight
  refine AddSubmonoid.sum_mem _ fun i _ => ?_
  rw [natCast_zsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure i.property) _

theorem SectionWeight.bound (h : SectionWeight d lam μ f) (red : G.Reductive) (hf : f ≠ 0) :
    d.metric μ μ ≤ d.metric lam lam := by
  obtain ⟨w,_,hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset d.reflections) (fun w => d.height (w.val μ)) Finset.univ_nonempty
  let y := w.val μ
  have hdom : d.Dominant y := by
    apply (d.dominant_iff_simple red y).mpr
    intro a ha
    let v : d.reflections := ⟨d.rootReflection a, d.reflection_mem a (mem_simpleRoots.mp ha).1⟩
    have hle : d.height (d.rootReflection a y) ≤ d.height y := hmax (v * w) (Finset.mem_univ _)
    have hht : d.height (d.rootReflection a y) = d.height y - 2 * Lattice.pair y (d.coroot a) := by
      rw [Data.reflection_apply, Data.height, sub_pair, smul_pair]
      change d.height y - Lattice.pair y (d.coroot a) * d.height a = _
      rw [d.simple_height red ha]
      ring
    omega
  obtain ⟨g,hg⟩ := d.reflections_normalize w.property
  have hg' : F.Implements g w.val := hg
  have h' : SectionWeight d lam y (G.regularL g f) :=
    ⟨d.inducedSpace_stable lam g f h.section_mem, hg'.weight h.eig⟩
  have hnz : G.regularL g f ≠ 0 := by
    intro hzero
    have he := congrArg (G.regularL g⁻¹) hzero
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at he
    exact hf he
  have he (z : F.P) (hz : z ∈ AddSubmonoid.closure (d.roots : Set F.P)) : 0 ≤ d.metric z y := by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      have hp := mul_nonneg (hdom z hz) (d.metric_nonneg z)
      rw [d.metric_pair hz,d.metric_symm y z] at hp
      omega
    | zero => simp [metric]
    | add u v _ _ hu hv => rw [d.index_metric_add]; exact add_nonneg hu hv
  have hm := he (lam-y) (h'.lower red hnz)
  have hn := d.metric_nonneg (lam-y)
  rw [metric_sub] at hm
  rw [metric_sub,d.metric_symm lam (lam-y),metric_sub,d.metric_symm y (lam-y),
    metric_sub,d.metric_symm y lam] at hn
  have hy : d.metric y y = d.metric μ μ := weyl_norm w.property μ
  omega

end
end CharTwo.PhaseTwo.AC
