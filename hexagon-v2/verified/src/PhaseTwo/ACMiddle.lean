import PhaseTwo.ACHexagon

/-! # Eliminating the weight-zero term of the quadratic root string -/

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


variable {r : d.Root a} {u v w : A}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem quadratic_fixed (p : F.Parameter a)
    (hu : ∀ t : K, G.regularL (p.u t) u = u + t • v + t^2 • w)
    (hw : ∀ t : K, G.regularL (p.u t) w = w) (t : K) : G.regularL (p.u t) v = v := by
  have he := hu (t+1)
  rw [p.add,map_mul,mul_apply_eq_comp,hu 1,one_pow,one_smul,one_smul,map_add,map_add,
    hu t,hw t,CharTwo.add_sq,one_pow,add_smul,one_smul,add_smul,one_smul] at he
  apply add_left_cancel (a := u+t • v+t^2 • w)
  apply add_right_cancel (b := w)
  exact he.trans (by abel)

theorem quadratic_reverse (red : G.Reductive) (h : Extreme d lam a u)
    (ha : a ∈ d.roots)
    (he : ∀ t : K, G.regularL (r.minus.u t) u = u + t • v + t^2 • w)
    (t : K) : G.regularL (r.plus.u t) w = w + t • v + t^2 • u := by
  have hm : Lattice.pair a (d.coroot a) = (↑(2:ℕ) : ℤ) := (d.reflection _ ha).1
  have hh (x : K) : G.regularL (r.plus.u x) (G.regularL r.n u) = w + x • v + x^2 • u := by
    apply extend_action r.plus (G.separating_of_smooth red.smooth)
      (v := fun x => w + x • v + x^2 • u)
    · intro y
      refine ⟨C (y.eval w) + X * C (y.eval v) + X^2 * C (y.eval u),fun z => ?_⟩
      simp only [eval_add,eval_C,eval_mul,eval_X,eval_pow,map_add,map_smul,smul_eq_mul]
    intro z
    have hz : (z : K) * (↑(z⁻¹) : K) = 1 := z.val_inv
    have hz' : (z : K)^2 * (↑(z⁻¹) : K) = (z : K) := by rw [pow_two,mul_assoc,hz,mul_one]
    rw [h.reciprocal red r ha hm,he,smul_add,smul_add,smul_smul,smul_smul,hz',← mul_pow,
      hz,one_pow,one_smul]
    abel
  have hz := hh 0
  rw [r.plus.zero,map_one,one_apply_eq_self,zero_pow (by decide : 2 ≠ 0),
    zero_smul,zero_smul,add_zero,add_zero] at hz
  exact hz ▸ hh t

theorem SectionWeight.large (h : SectionWeight d lam 0 v) (red : G.Reductive)
    (p : F.Parameter a) (hl : d.metric lam lam < d.metric a a) (t : K) :
    G.regularL (p.u t) v = v := by
  apply Truncated.constant _ (G.separating_of_smooth red.smooth)
  apply h.truncate red
  intro n hn
  rw [zero_add,← natCast_zsmul,metric_smul,d.metric_symm a,metric_smul]
  have h1 : (1 : ℤ) ≤ (n : ℤ) := by omega
  have h2 := le_mul_of_one_le_left (d.metric_nonneg a) h1
  exact hl.trans_le (h2.trans (le_mul_of_one_le_left
    ((d.metric_nonneg a).trans h2) h1))

theorem Hexagon.quadratic {s m : Node d} (h : Hexagon d s m) (red : G.Reductive)
    (p : d.RootGroups) (hu : Extreme d (shortTop s m) s.val u) :
    ∃ w : A, Extreme d (shortTop s m) (-s.val) w ∧ StringEdge (rootAt p s) 2 u w := by
  let r := rootAt p s
  have ha := node_root s
  have sep := G.separating_of_smooth red.smooth
  let v := lineCoeff r.minus 1 u
  let w := lineCoeff r.minus 2 u
  have hup := (hu.plus_bound red r ha (m := 0) (by rw [diag_pair]; decide)).constant sep
  have hdown : ∀ t : K, G.regularL (r.minus.u t) u = u + t • v + t^2 • w :=
    (hu.minus_bound red r ha (m := 2) (by rw [diag_pair]; decide)).quadratic sep
  have hraise := quadratic_reverse red hu ha hdown
  have hw : Extreme d (shortTop s m) (-s.val) w := by
    have hw' := hu.line r.minus sep 2
    rw [two_smul,← add_assoc,add_neg_cancel,zero_add] at hw'
    refine ⟨hw',?_⟩
    rw [metric_neg,d.metric_symm s.val,metric_neg,neg_neg,hu.norm]
  have hdn := (hw.minus_bound red r ha (m := 0)
    (by rw [neg_pair,diag_pair]; decide)).constant sep
  have hv : SectionWeight d (shortTop s m) 0 v := by
    have hv' := hu.line r.minus sep 1
    rw [one_smul,add_neg_cancel] at hv'
    exact hv'
  have hz : v = 0 := by
    apply hv.neutral_zero red p h.top_nonzero
    intro i
    rcases h.1 i with e|e <;> subst i
    · exact ⟨quadratic_fixed r.plus hraise hup,quadratic_fixed r.minus hdown hdn⟩
    have hlt := hu.norm.symm.trans_lt h.longer
    exact ⟨hv.large red _ hlt,hv.large red _ (by
      rw [metric_neg,d.metric_symm m.val,metric_neg,neg_neg]; exact hlt)⟩
  refine ⟨w,hw,hup,hdn,fun t => ?_,fun t => ?_⟩
  · rw [hraise,hz,smul_zero,add_zero]
  rw [hdown,hz,smul_zero,add_zero]

end
end CharTwo.PhaseTwo.AC
