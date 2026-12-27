import PhaseTwo.ManuscriptEarlyFormsParameter
import CharTwo.VertexRightFields
import CharTwo.SymbolRelativeDensity
import Mathlib.Algebra.Polynomial.Taylor

/-! # Ordinary exponential parameters detect subgroup membership in characteristic zero

The right invariant derivation preserves a closed subgroup's vanishing
ideal when its tangent belongs to that subgroup. Applying it repeatedly
to a parameter proves vanishing of every polynomial coefficient.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.Lattice Polynomial
set_option autoImplicit false

variable {L B : Type} [Field L] [Infinite L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {a : D.P}

theorem parameterWeight (p : D.Parameter a) : D.T.Weight a (Forms.Parameter.vector p) := by
  have h := Path.tangent_weight p.scaled (by decide : 0 < 1) (Path.first_flat _)
  rw [Nat.cast_one,one_zsmul] at h
  exact h

theorem parameterIn (p : D.Parameter a) {J : Subgroup (H.Point L)} (h : ∀ x, p.u x ∈ J) :
    Forms.Parameter.vector p ∈ subgroupLie J := by
  intro z hz
  have hz' : p.path.eval z = 0 := by
    apply Polynomial.funext
    intro t
    rw [← Point.specializeAt_eval,p.path_at,hz _ (h t),eval_zero]
  rw [Forms.Parameter.vector_apply,hz',coeff_zero]

variable {J : Subgroup (H.Point L)} {x : B} {v : H.lie}

omit [Infinite L] in
theorem vanishesField (sep : H.separating) (hv : v ∈ subgroupLie J)
    (hx : ∀ g ∈ J, g.eval x = 0) : ∀ g ∈ J, g.eval (Cartier.field H v x) = 0 := by
  intro g hg
  rw [← H.regular_apply,Cartier.value sep]
  apply hv
  intro u hu
  rw [← H.regular_apply,H.regular_left,inv_inv,H.regular_apply]
  exact hx _ (J.mul_mem hg hu)

theorem pathDerivative (sep : H.separating) (p : D.Parameter a) (x : B) :
    p.path.eval (Cartier.field H (Forms.Parameter.vector p) x) =
      derivative (p.path.eval x) := by
  apply Polynomial.funext
  intro t
  rw [← Point.specializeAt_eval,p.path_at,← H.regular_apply,Cartier.value sep,
    Forms.Parameter.vector_apply,← taylor_coeff_one]
  apply congrArg (fun y : L[X] => y.coeff 1)
  apply Polynomial.funext
  intro s
  rw [taylor_apply,eval_comp,eval_add,eval_X,eval_C,← Point.specializeAt_eval,
    ← Point.specializeAt_eval,p.path_at,p.path_at,← H.regular_apply,H.regular_left,inv_inv,
    H.regular_apply,add_comm s t,p.add]

theorem parameterInside [CharZero L] (sep : H.separating) (p : D.Parameter a)
    (hj : H.Closed (J : Set (H.Point L))) (hv : Forms.Parameter.vector p ∈ subgroupLie J) :
    ∀ t, p.u t ∈ J := by
  have all : ∀ k : ℕ, ∀ y : B, (∀ g ∈ J, g.eval y = 0) → (p.path.eval y).coeff k = 0 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      rw [coeff_zero_eq_eval_zero,← Point.specializeAt_eval,p.path_at,p.zero,hy _ J.one_mem]
    | succ k ih =>
      intro y hy
      have h := ih _ (vanishesField sep hv hy)
      rw [pathDerivative sep,coeff_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
  intro t
  apply hj.test
  intro y hy
  have he : p.path.eval y = 0 := by
    ext k
    rw [coeff_zero]
    exact all k y hy
  rw [← p.path_at,Point.specializeAt_eval,he,eval_zero]

theorem parameterIff [CharZero L] (sep : H.separating) (p : D.Parameter a)
    (hj : H.Closed (J : Set (H.Point L))) :
    Forms.Parameter.vector p ∈ subgroupLie J ↔ ∀ t, p.u t ∈ J :=
  ⟨parameterInside sep p hj,parameterIn p⟩

#print axioms parameterIff

end PhaseTwo.Manuscript.Forms.Realization
