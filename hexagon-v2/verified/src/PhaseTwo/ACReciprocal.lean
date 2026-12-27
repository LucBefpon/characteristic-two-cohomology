import PhaseTwo.ACString

/-! # Reciprocity of root lines in a rank-one subgroup -/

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


variable {μ : F.P} {f g : A} {r : d.Root a}

structure StringEdge (r : d.Root a) (m : ℕ) (f g : A) : Prop where
  up : ∀ t, G.regularL (r.plus.u t) f = f
  down : ∀ t, G.regularL (r.minus.u t) g = g
  raise : ∀ t : K, G.regularL (r.plus.u t) g = g + t^m • f
  lower : ∀ t : K, G.regularL (r.minus.u t) f = f + t^m • g

structure Neutral (r : d.Root a) (f : A) : Prop where
  up : ∀ t, G.regularL (r.plus.u t) f = f
  down : ∀ t, G.regularL (r.minus.u t) f = f

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SectionWeight.scale (h : SectionWeight d lam μ f) (t : TorusPoints K F.rank) :
    G.regularL (F.T.τ t) f = (character μ t : K) • f := by
  have hw := (d.weights.mem_eig _).mp h.eig _ ⟨t,rfl⟩
  change G.regularL (F.T.τ t) f = F.T.χ μ _ • f at hw
  rwa [F.T.χ_apply] at hw

theorem Extreme.fixed (h : Extreme d lam μ f) (red : G.Reductive) (r : d.Root a)
    (ha : a ∈ d.roots) (h0 : Lattice.pair μ (d.coroot a) = 0) : Neutral r f := by
  have sep := G.separating_of_smooth red.smooth
  exact ⟨(h.plus_bound red r ha (m := 0) (by omega)).constant sep,
    (h.minus_bound red r ha (m := 0) (by omega)).constant sep⟩

theorem Extreme.reciprocal (h : Extreme d lam μ f) (red : G.Reductive) (r : d.Root a)
    (ha : a ∈ d.roots) {m : ℕ} (hm : Lattice.pair μ (d.coroot a) = (m : ℤ)) (z : Kˣ) :
    G.regularL (r.plus.u (z : K)) (G.regularL r.n f) =
      (z : K)^m • G.regularL (r.minus.u (↑(z⁻¹) : K)) f := by
  have hup := (h.plus_bound red r ha (m := 0) (by omega)).constant
    (G.separating_of_smooth red.smooth)
  rw [r.gauss,inv_inv,map_mul,mul_apply_eq_comp,hup,map_mul,mul_apply_eq_comp,
    h.scale,character_pair,hm,zpow_natCast,Units.val_pow_eq_pow_val,map_smul,smul_smul,
    ← mul_pow,show (z : K) * (↑(z⁻¹) : K) = 1 from z.val_inv,one_pow,one_smul,
    map_mul,mul_apply_eq_comp]

omit [Algebra.FiniteType K A] in
theorem extend_action (p : F.Parameter a) (sep : G.separating)
    {x : A} {v : K → A} (hv : ∀ y : G.Point K, ∃ q : K[X], ∀ t, q.eval t = y.eval (v t))
    (hu : ∀ z : Kˣ, G.regularL (p.u (z : K)) x = v z) (t : K) :
    G.regularL (p.u t) x = v t := by
  apply sep
  intro y
  obtain ⟨q,hq⟩ := hv y
  have he : linePoly p x y = q := by
    apply poly_units_ext
    intro z
    rw [← action_eval,hu,hq]
  rw [action_eval,he,hq]

theorem Extreme.reverse (h : Extreme d lam μ f) (red : G.Reductive) (r : d.Root a)
    (ha : a ∈ d.roots) {m : ℕ} (hm : Lattice.pair μ (d.coroot a) = (m : ℤ))
    (hpos : 0 < m) (he : ∀ t : K, G.regularL (r.minus.u t) f = f + t^m • g) :
    G.regularL r.n f = g ∧ (∀ t : K, G.regularL (r.plus.u t) g = g + t^m • f) := by
  have hh (t : K) : G.regularL (r.plus.u t) (G.regularL r.n f) = g + t^m • f := by
    apply extend_action r.plus (G.separating_of_smooth red.smooth) (v := fun t => g + t^m • f)
    · intro y
      refine ⟨C (y.eval g) + X^m * C (y.eval f),fun t => ?_⟩
      rw [eval_add,eval_C,eval_mul,eval_pow,eval_X,eval_C,map_add,map_smul,smul_eq_mul]
    intro z
    rw [h.reciprocal red r ha hm,he,smul_add,smul_smul,← mul_pow,
      show (z : K) * (↑(z⁻¹) : K) = 1 from z.val_inv,one_pow,one_smul,add_comm]
  have hz := hh 0
  rw [r.plus.zero,map_one,one_apply_eq_self,zero_pow hpos.ne',zero_smul,add_zero] at hz
  exact ⟨hz,fun t => by nth_rw 1 [← hz]; exact hh t⟩

theorem Extreme.step (h : Extreme d lam μ f) (red : G.Reductive) (r : d.Root a)
    (ha : a ∈ d.roots) (hm : Lattice.pair μ (d.coroot a) = 1) :
    Extreme d lam (μ-a) (G.regularL r.n f) ∧ StringEdge r 1 f (G.regularL r.n f) := by
  have sep := G.separating_of_smooth red.smooth
  have hl := (h.minus_bound red r ha (m := 1) (by omega)).linear sep
  have h1 (t : K) : G.regularL (r.minus.u t) f = f + t^1 • lineCoeff r.minus 1 f := by
    rw [pow_one,hl]
  obtain ⟨hn,hr⟩ := h.reverse red r ha (m := 1) (by omega) (by decide) h1
  have hwe := h.line r.minus sep 1
  rw [one_smul,← sub_eq_add_neg] at hwe
  have hnorm := d.metric_invariant ha μ μ
  rw [reflection_apply,hm,one_smul,h.norm] at hnorm
  have hx : Extreme d lam (μ-a) (lineCoeff r.minus 1 f) := ⟨hwe,hnorm⟩
  have hm' : Lattice.pair (μ-a) (d.coroot a) = -1 := by
    rw [sub_pair,hm,(d.reflection _ ha).1]
    decide
  rw [hn]
  exact ⟨hx,(h.plus_bound red r ha (m := 0) (by omega)).constant sep,
    (hx.minus_bound red r ha (m := 0) (by omega)).constant sep,hr,h1⟩

end
end CharTwo.PhaseTwo.AC
