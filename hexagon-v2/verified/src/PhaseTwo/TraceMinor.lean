import PhaseTwo.TraceJets
import PhaseTwo.TraceOrbit
import CharTwo.HighestCoefficients
import CharTwo.VertexRhoSquare

/-!
# A highest vector on the reduced cover

Pull back the extremal coefficient of weight the positive root sum
along the conjugation map and take its square root. The infinitesimal
calculation in TraceJets applies to each root, using the vanishing
theorem for derivatives of the normalized highest section.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Lattice CharTwo.Highest
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A]
    [Algebra K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {n : G.Point K} {a v : A}

def Upper (F : G.Flag) (v : A) : Prop := ∀ u ∈ F.U, G.regularR u v = v

def RootConstant (F : G.Flag) (v : A) : Prop :=
  ∀ ⦃α : F.P⦄, α ≠ 0 → ∀ ⦃w : G.lie⦄, F.T.Weight α w → field G w v = 0

omit [CharP K 2] [IsAlgClosed K] in
theorem RootConstant.longest (hv : RootConstant F v) (hn : n⁻¹ = n)
    (hw : F.Implements n d.w₀.toLinearMap) : RootConstant F (G.regularR n v) := by
  intro α hα w hwt
  have ht : F.T.Weight (d.w₀ α) (localAd n w) := hw.adjoint hwt
  have h0 : d.w₀ α ≠ 0 := fun he => hα (d.w₀.injective (he.trans (map_zero _).symm))
  have h1 := congrArg (G.regularR n) (hv h0 ht)
  have he : n*n = 1 := by nth_rw 1 [← hn]; exact inv_mul_cancel _
  rwa [Cartier.conjugate,← localAd_mul,he,localAd_one,map_zero] at h1

variable [Algebra.FiniteType K A]

theorem rootValue_exists (red : G.Reductive) (hn : n^2 = 1) (ha : G.σ a = a) :
    ∃ v, RootValue n a v ∧ LeftFixed n v := by
  let b : G.T := Symbol.cls G.σ.toRingHom ⟨a,ha⟩
  let Y := G.involutionAction red.smooth
  let y := involutionEval n hn
  obtain ⟨u,hu,he⟩ := Y.orbitAt_root y red.smooth (G.evalT_invariant red.smooth b)
  refine ⟨G.σ u,fun g => ?_,fun g hg => ?_⟩
  · rw [← Point.inv_eval,← map_pow,he]
    have h := DFunLike.congr_fun (involution_orbit_test n hn red.smooth g⁻¹) a
    have hb : base K n = n := by ext u; exact Algebra.algebraMap_self_apply _
    rw [AlgHom.comp_apply,AlgHom.comp_apply,hb,inv_inv] at h
    exact h
  rw [← G.regular_inv']
  exact congrArg G.σ (hu g ((CharTwo.Extension.Splitting.mem_involution_stabilizer_iff
    red.smooth hn g).mpr hg))

omit [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2] in
theorem RootValue.translated (h : RootValue n a v) (u g : G.Point K) :
    (g.eval (G.regularR u v))^2 = (g⁻¹*n*g).eval (G.conjugation.act u a) := by
  rw [← G.regular_apply,G.regular_right,G.regular_apply,h,G.conjugation_act,
    ← Hom.point_eval,conjugate_at,mul_inv_rev]
  simp only [mul_assoc]

omit [Algebra.FiniteType K A] in
theorem RootValue.constant (h : RootValue p.n a v) (sep : G.separating)
    (hs : p.RootSpaces) (ha : G.σ a = a) (hd : RootConstant F a) : RootConstant F v := by
  intro α hα w hw
  by_cases h0 : w = 0
  · rw [h0,map_zero,LinearMap.zero_apply]
  have ht (q : F.Parameter α) : field G q.vector v = 0 :=
    h.derivative sep (hs.support.strong p).n_inv ha q (hd hα q.vector_weight)
  rcases hs.support _ hα _ h0 hw with hp | hm
  · obtain ⟨c,rfl⟩ := hs.plus _ hp _ hw
    rw [map_smul,LinearMap.smul_apply,ht,smul_zero]
  obtain ⟨c,rfl⟩ := hs.minus _ hm _ (by rw [neg_neg];exact hw)
  have hneg : - -α ≠ 0 := by rwa [neg_neg]
  have hz := h.derivative sep (hs.support.strong p).n_inv ha (p.root _ hm).minus
    (hd hneg (p.root _ hm).minus.vector_weight)
  rw [map_smul,LinearMap.smul_apply,hz,smul_zero]

theorem principal_constant (red : G.Reductive) (q : d.SectionData)
    (hs : q.parameters.RootSpaces) (hr : d.NoDouble) (hl : d.Dominant d.rootSum) :
    RootConstant F (principalMinor red F d d.rootSum hl) := by
  have hm := (induced_iff q.separates).mp (q.highestRho_mem hs)
  have he : principalMinor red F d d.rootSum hl = q.highestRho hs :=
    minor_unique red F d (principalMinor_spec red F d _ hl)
      ⟨q.topSection_one _,(q.topSection_high _).2,hm.1,hm.2⟩
  rw [he]
  intro α hα w hw
  by_cases h0 : w = 0
  · rw [h0,map_zero,LinearMap.zero_apply]
  rcases hs.support _ hα _ h0 hw with hp | hn
  · exact q.highestRho_derivative hs hr hp hw
  obtain ⟨c,rfl⟩ := hs.minus _ hn _ (by rw [neg_neg];exact hw)
  rw [map_smul,LinearMap.smul_apply,hm.2.kills q.separates,smul_zero]

theorem exists_upper (red : G.Reductive) (q : d.SectionData)
    (hs : q.parameters.RootSpaces) (hr : d.NoDouble)
    (hw : F.Implements q.parameters.n d.w₀.toLinearMap) :
    ∃ v : A, LeftFixed q.parameters.n v ∧ v ≠ 0 ∧ G.ε v = 1 ∧ Upper F v ∧ Eigen F d.rootSum v ∧
      RootConstant F v := by
  let r : d.CascadeParameters := ⟨q.parameters.member⟩
  have hl : d.Dominant d.rootSum := ((d.mem_Λ _).mp (q.rhoIndex hs).property).2
  let a := extremalCoeff red F d r d.rootSum hl
  have ha : G.σ a = a := extremalCoeff_fixed_of_Γ red F d r
    ((d.mem_Γ _).mpr q.opposes.sum_fixed) hl
  obtain ⟨hn,_,_,_⟩ := r.manuscript red
  obtain ⟨v,hv,hf⟩ := rootValue_exists red hn ha
  have hd : RootConstant F a :=
    (principal_constant red q hs hr hl).longest (hs.support.strong q.parameters).n_inv hw
  have he : G.ε v = 1 := by
    have h := hv 1
    rw [Point.one_eval,Algebra.algebraMap_self_apply,inv_one,one_mul,mul_one,
      show r.n.eval a = 1 from extremalCoeff_at_n red F d r _ hl] at h
    exact frobenius_inj K 2 (h.trans (one_pow 2).symm)
  refine ⟨v,hf,?_,he,?_,?_,hv.constant q.separates hs ha hd⟩
  · intro h0
    rw [h0,map_zero] at he
    exact zero_ne_one he
  · intro u hu
    apply q.separates
    intro g
    apply frobenius_inj K 2
    rw [frobenius_def,frobenius_def,hv.translated,hv,
      show G.conjugation.act u a = a from extremalCoeff_conjugation_upper red F d r hl hu]
  intro t
  apply q.separates
  intro g
  apply frobenius_inj K 2
  rw [frobenius_def,frobenius_def,hv.translated,map_smul,smul_eq_mul,mul_pow,hv]
  unfold a
  rw [extremalCoeff_conjugation_torus,← q.opposes.sum_fixed,character_add,Units.val_mul,
    map_smul,smul_eq_mul,pow_two]

end
end PhaseTwo.Trace
