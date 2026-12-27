import EveCartierDivisor

/-!
# The residual weight and its simple root strings

A B-canonical operator written in the dual frame has a torus-fixed
multiplier with affine simple-root translates. Division of its square
by the highest function therefore gives weight −2ρ and strings in t².
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.Canonical PhaseTwo.ManuscriptEmbedding PhaseTwo.Trace
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 170000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {C S : R →+ R} {a w v z : R}

theorem multiplier_action (f : Frame p X j C v z) (s : BCanonical d X S)
    (ha : ∀ x, S x = C (a*x)) :
    (∀ t, X.act (F.T.τ t) a = a) ∧
    ∀ α ∈ simpleRoots d.roots, ∀ r : d.Root α, ∃ b : R,
      ∀ t : K, X.act (r.plus.u t) a = a + t • b := by
  constructor
  · intro t
    apply f.dual.ext
    intro x
    have h := s.torus t (X.act (F.T.τ t)⁻¹ x)
    rw [ha,ha,f.invariant,map_mul,act_inv_apply] at h
    exact h
  intro α hα r
  obtain ⟨U,hU,he⟩ := s.root α hα r
  obtain ⟨b,hb⟩ := f.dual.spans U hU
  refine ⟨b,fun t => f.dual.ext fun x => ?_⟩
  have h := he t x
  rw [ha,ha,hb,f.invariant,map_mul,act_inv_apply] at h
  rw [add_mul,smul_mul_assoc,← mul_smul_comm,map_add]
  exact h

variable [IsDomain R]

theorem quotient_action (f : Frame p X j C v z) (s : BCanonical d X S)
    (ha : ∀ x, S x = C (a*x)) (hw : a^2 = v*w) :
    G.σ (j w) ∈ d.weights.eig G.regularL (-d.rootSum) ∧
    ∀ α ∈ simpleRoots d.roots, ∀ r : d.Root α, ∃ y : A,
      ∀ t : K, G.regularL (r.plus.u t) (G.σ (j w)) = G.σ (j w) + t^2 • y := by
  obtain ⟨haT,haU⟩ := multiplier_action f s ha
  have hj (g : G.Point K) (x : R) : G.σ (j (X.act g x)) = G.regularL g (G.σ (j x)) := by
    rw [f.chart.act,G.regular_inv']
  constructor
  · apply (d.weights.mem_eig _).mpr
    rintro _ ⟨t,rfl⟩
    change G.regularL _ _ = F.T.χ (-d.rootSum) _ • _
    rw [F.T.χ_apply]
    have hv : X.act (F.T.τ t) v = (character d.rootSum t : K) • v :=
      f.chart.inj (by rw [f.chart.act,f.weight,map_smul])
    have ht := congrArg (X.act (F.T.τ t)) hw
    rw [map_pow,haT,hw,map_mul,hv,smul_mul_assoc] at ht
    have he : X.act (F.T.τ t) w = (character (-d.rootSum) t : K) • w := by
      apply mul_left_cancel₀ f.nonzero
      rw [mul_smul_comm,ht,smul_smul,character_neg,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
    rw [← hj,he,map_smul,map_smul]
  intro α hα r
  obtain ⟨b,hb⟩ := haU α hα r
  have ht (t : K) : v*w + t^2 • (b^2) = v * X.act (r.plus.u t) w := by
    have hv : X.act (r.plus.u t) v = v :=
      f.chart.inj ((f.chart.act _ _).trans (f.high _ (r.positive t)))
    have h := congrArg (X.act (r.plus.u t)) hw
    rw [map_pow,hb,AffineGroup.add_sq K,hw,smul_pow,map_mul,hv] at h
    exact h
  let c := X.act (r.plus.u 1) w - w
  have hc : v*c = b^2 := by
    unfold c
    rw [mul_sub,← ht,one_pow,one_smul,add_sub_cancel_left]
  refine ⟨G.σ (j c),fun t => ?_⟩
  have he : X.act (r.plus.u t) w = w + t^2 • c := by
    apply mul_left_cancel₀ f.nonzero
    rw [mul_add,mul_smul_comm,hc,ht]
  rw [← hj,he,map_add,map_add,map_smul,map_smul]

#print axioms multiplier_action
#print axioms quotient_action
end EveCartier
end
