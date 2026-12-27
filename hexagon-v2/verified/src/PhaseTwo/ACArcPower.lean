import PhaseTwo.ACWidth

/-! # Odd powers of affine-linear functions on dilating lower arcs -/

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

omit [IsAlgClosed K] in
theorem odd_line (p : K[X]) {r : ℕ}
    (hdeg : p.natDegree ≤ 2*r+1) (hp : ∃ q : K[X], p = q^(2*r+1)) (t : K) :
    p.eval t * p.coeff 0 ^ (2*r) = (p.coeff 0 + t * p.coeff 1) ^ (2*r+1) := by
  obtain ⟨q,rfl⟩ := hp
  rw [natDegree_pow] at hdeg
  have hq : q.natDegree ≤ 1 := by
    by_contra! hn
    have h := Nat.mul_le_mul_right (2*r+1) (show 2 ≤ q.natDegree from hn)
    nlinarith
  have he : q.eval t = q.coeff 0 + t * q.coeff 1 := by
    rw [eval_eq_sum_range' (by omega : q.natDegree < 2),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,zero_add,
      pow_zero,mul_one,pow_one,mul_comm _ t]
  rw [first_odd, coeff_zero_eq_eval_zero (q^_),eval_pow,eval_pow,← coeff_zero_eq_eval_zero,
    ← pow_mul,Nat.mul_comm (2*r+1) (2*r),pow_mul,← mul_pow,he]
  congr 1
  rw [pow_succ]
  ring

theorem dense_cancel (red : G.Reductive) {a b c : A} (hc : c ≠ 0)
    (h : ∀ g : G.Point K, g.eval c ≠ 0 → g.eval a = g.eval b) : a = b := by
  let := red.domain
  apply mul_left_cancel₀ hc
  apply G.separating_of_smooth red.smooth
  intro g
  rw [map_mul,map_mul]
  by_cases hn : g.eval c = 0
  · rw [hn,zero_mul,zero_mul]
  rw [h g hn]

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem shift_const (f : A) (g h : G.Point K) :
    G.ε (shift f g h) = g.eval (G.regularR h f) := by
  rw [← G.regular_one,G.regular_apply,shift_eval,mul_one,← G.regular_apply _ g,G.regular_right]
  rfl

theorem shift_jet (red : G.Reductive) (f : A) (g h : G.Point K) (v : G.lie) :
    v.val.lin (shift f g h) = g.eval (field G v (G.regularR h f)) := by
  rw [← G.regular_apply,Cartier.value (G.separating_of_smooth red.smooth)]
  rfl

omit [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] in
theorem shift_point (f : A) (g h u : G.Point K) :
    u.eval (shift f g h) = g.eval (G.regularR (u*h) f) := by
  rw [shift_eval,← G.regular_apply _ g,G.regular_right,mul_assoc]
  rfl

variable {f : A} {r : ℕ} {c : G.Arc K}

theorem arc_power_of_width (red : G.Reductive) (h : G.Point K)
    (hp : PowerPath f r ⟨c.family⟩ h)
    (hw : ∀ g : G.Point K, (c.family (shift f g h)).natDegree ≤ 2*r+1)
    (g : G.Point K) (t : K) :
    (c.specialize t).eval (shift f g h) * G.ε (shift f g h) ^ (2*r) =
      (G.ε (shift f g h) + t * c.tangent.val.lin (shift f g h)) ^ (2*r+1) := by
  obtain ⟨b,hb,he⟩ := hp
  have haux (u : G.Point K) (hu : u.eval b ≠ 0) :
      (c.specialize t).eval (shift f u h) * G.ε (shift f u h) ^ (2*r) =
        (G.ε (shift f u h) + t * c.tangent.val.lin (shift f u h)) ^ (2*r+1) := by
    have h₀ : (c.family (shift f u h)).coeff 0 = G.ε (shift f u h) := by
      rw [coeff_zero_eq_eval_zero,← Arc.specialize_eval,c.specialize_zero,Point.one_eval,
        Algebra.algebraMap_self_apply]
    rw [c.specialize_eval,← h₀,c.tangent_apply]
    exact odd_line _ (hw u) (he u hu) _
  have hreg : G.regularR (c.specialize t*h) f * (G.regularR h f) ^ (2*r) =
      (G.regularR h f + algebraMap K A t * field G c.tangent (G.regularR h f)) ^ (2*r+1) := by
    apply dense_cancel red hb
    intro u hu
    rw [map_mul,map_pow,map_pow,map_add,map_mul u.eval,AlgHom.commutes,Algebra.algebraMap_self_apply,
      ← shift_const f u h,← shift_point f u h (c.specialize t),← shift_jet red]
    exact haux u hu
  rw [shift_point,shift_const,shift_jet red]
  have h₁ := congrArg g.eval hreg
  rw [map_mul,map_pow,map_pow,map_add,map_mul g.eval,AlgHom.commutes,
    Algebra.algebraMap_self_apply] at h₁
  exact h₁

/-- It suffices to work with a dominant weight restricting on simple coroots to
zero or one common odd integer, and whose cascade degree is at most that integer. -/
def Natural (d : F.Data) (lam : F.P) (r : ℕ) : Prop :=
  d.Dominant lam ∧ Multiplicity d lam r ∧ d.degree lam ≤ (↑(2*r+1 : ℕ) : ℤ)

theorem minor_arc_power (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (hf : F.Minor lam f) (hn : Natural d lam r)
    (hc : c.Dilates d) (hl : ∀ t : K, c.specialize t ∈ F.Uminus)
    (g h : G.Point K) (t : K) :
    (c.specialize t).eval (shift f g h) * G.ε (shift f g h) ^ (2*r) =
      (G.ε (shift f g h) + t * c.tangent.val.lin (shift f g h)) ^ (2*r+1) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have hp := minor_power_path red hn.1 hf hn.2.1 (rank.rootGroups hd)
    (y := ⟨c.family⟩) c.specialize_zero (fun s => hf.lower _ (hl s)) h
  exact arc_power_of_width red h hp (fun g => minor_width red hi hf hn.2.2 hc g h) g t

end
end CharTwo.PhaseTwo.AC
