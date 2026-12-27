import EveCartierLowest

/-!
# Identifying the coordinate operator from its retained properties

Besides the canonical action we use compatibility with B-stable prime
divisors. This additional condition is essential to the argument.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.Canonical PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 190000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}

theorem quotient_highest [IsDomain R] (red : G.Reductive)
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {C S : R →+ R} {a w v z : R}
    (f : Frame p X j C v z) (s : BCanonical d X S)
    (ha : ∀ x, S x = C (a*x)) (hw : a^2 = v*w) (hne : w ≠ 0) :
    d.weights.Highest X.rep.onPoints d.rootSum (X.act p.n w) := by
  obtain ⟨hx,he⟩ := quotient_action f s ha hw
  have hj (g : G.Point K) : G.σ (j (X.act g w)) = G.regularL g (G.σ (j w)) := by
    rw [f.chart.act,G.regular_inv']
  have hi := G.involutive.injective.comp f.chart.inj
  have hx' : G.σ (j w) ≠ 0 := fun hh => hne (hi (hh.trans (by
    simp only [Function.comp_apply,map_zero])))
  have hu := quotient_lowest red p hx' hx he
  have hw' : w ∈ d.weights.eig X.rep.onPoints (-d.rootSum) := by
    apply (d.eig_iff _).mpr
    intro t
    apply hi
    have h := (d.weights.mem_eig _).mp hx (F.T.τ t) ⟨t,rfl⟩
    change _ = F.T.χ (-d.rootSum) _ • _ at h
    rw [F.T.χ_apply] at h
    simp only [Function.comp_apply,act_rep,hj,map_smul,h]
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let := red.domain
  have hi' := (f.roots.longest rank.central).weight hw'
  have hsum : d.w₀ (-d.rootSum) = d.rootSum := by
    rw [map_neg]
    exact (d.orderSectionData red).opposes.sum_fixed.symm
  rw [LinearEquiv.coe_coe,hsum,act_rep] at hi'
  refine ⟨hi',fun u h => ?_⟩
  have hu' : X.act (p.n⁻¹*u*p.n) w = w := hi ((hj _).trans (hu _ (f.roots.upper h)))
  have e : u*p.n = p.n*(p.n⁻¹*u*p.n) := by group
  rw [act_rep,← AlgHom.comp_apply,← X.act_mul,e,X.act_mul,AlgHom.comp_apply,hu']

variable {red : G.Reductive} {j : Untwist K G.T →ₐ[K] A}
    {C S : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}

/-- An affine criterion using only hypotheses retained in the released
base comparison. Its proof does not require a character ρ. -/
theorem divisors_eq (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (s : BCanonical d (G.tateUntwist red.smooth) S)
    (hB : ∀ P : Ideal (Untwist K G.T), Divisor P → BStable F (G.tateUntwist red.smooth) P →
      ∀ x ∈ P, S x ∈ P) : S = sectionMap C z := by
  let R := Untwist K G.T
  let X := G.tateUntwist red.smooth
  let := red.domain
  let := G.coordinate_char
  let : IsDomain R := Function.Injective.isDomain j f.chart.inj
  let : Algebra.FiniteType K R := finite_untwist_tate red p
  let := Algebra.FiniteType.isNoetherianRing K R
  let : IsIntegrallyClosed R := ((CharTwo.theoremA K).at_group G red).tate_ring.normal
  obtain ⟨a,ha⟩ := f.dual.spans S s.linear
  have ha₁ : C a = 1 := by simpa only [ha,mul_one] using s.one
  have ha₀ : a ≠ 0 := fun h => zero_ne_one ((map_zero C).symm.trans (h ▸ ha₁))
  obtain ⟨w,hw⟩ := divisor_bound red f hB ha
  have hw₀ : w ≠ 0 := fun e => pow_ne_zero 2 ha₀ (by rw [hw,e,mul_zero])
  have hh := quotient_highest red f s ha hw hw₀
  have hn : X.act p.n w ≠ 0 := fun h => hw₀ (by
    have e := congrArg (X.act p.n⁻¹) h
    rw [← AlgHom.comp_apply,← X.act_mul,inv_mul_cancel,X.act_one,AlgHom.id_apply,map_zero] at e
    exact e)
  obtain ⟨u⟩ := (d.schemeTheoremB red).original.tate_weights.upper
  let i : d.Λ := ⟨_,(sum_label red d).1⟩
  obtain ⟨c,hc,e⟩ := line_scalar u i hh (frame_highest (red := red) f) hn f.nonzero
  have hw' : w = c • X.act p.n v := by
    have h := congrArg (X.act p.n⁻¹) e
    change X.act p.n⁻¹ (X.act p.n w) = X.act p.n⁻¹ (c • v) at h
    rw [← AlgHom.comp_apply,← X.act_mul,inv_mul_cancel,X.act_one,AlgHom.id_apply,map_smul,
      (f.roots.support.strong p).n_inv] at h
    exact h
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have hb₀ : b ≠ 0 := fun h => hc (by rw [← hb,h,zero_pow (by decide : 2 ≠ 0)])
  have he : a = b • z := by
    apply f.chart.inj
    apply frobenius_inj A 2
    rw [frobenius_def,frobenius_def,← map_pow,← map_pow,hw,hw',smul_pow,hb,f.square,mul_smul_comm]
  obtain ⟨t,_,ht,h⟩ := normalize (red := red) f f.dual ⟨b,hb₀,he⟩
  have ht₁ : t = 1 := (algebraMap K R).injective (ht.symm.trans (ha₁.trans (map_one _).symm))
  exact AddMonoidHom.ext fun x => (ha x).trans ((h x).trans (by rw [ht₁,one_smul]))

theorem onCharts_eq (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (s : OnCharts d (G.tateUntwist red.smooth) S) : S = sectionMap C z := by
  let := s.all.choose
  let := s.all.choose_spec.choose
  obtain ⟨_,ht,_⟩ := s.all.choose_spec.choose_spec (FractionRing (Untwist K G.T))
  exact divisors_eq (red := red) f s.canonical ht.borel

theorem coordinated_eq (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    (FrobBridge.coordinated red d).choose_spec.choose = sectionMap C z :=
  onCharts_eq (red := red) f (FrobBridge.coordinated red d).choose_spec.choose_spec.choose_spec.1

#print axioms quotient_highest
#print axioms divisors_eq
#print axioms onCharts_eq
#print axioms coordinated_eq
end EveCartier
end
