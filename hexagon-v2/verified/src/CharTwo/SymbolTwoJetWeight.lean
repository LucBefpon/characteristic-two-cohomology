import CharTwo.SymbolTwoJet
import CharTwo.SymbolCascadeMixed

/-!
# Detecting commutators on the tangent spaces

For a two-parameter family with both axes constant, every first
nonconstant bidegree defines a tangent vector. Equivariance makes
the vector a prescribed adjoint eigenvector. If no such eigenvector
can occur then the entire polynomial family is constant.
-/
namespace CharTwo.AffineGroup.TwoJet
open Polynomial CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {a b : F.P}
  {P : G.Point (Ring K)} {i j : ℕ}

abbrev sample (P : G.Point (Ring K)) (x y : K) : G.Point K := Point.extend (test x y) P

def Flat (P : G.Point (Ring K)) (k : ℕ) : Prop :=
  ∀ p : A, ∀ u v, 0 < u+v → u+v < k → ((P.eval p).coeff u).coeff v = 0

def component (P : G.Point (Ring K)) (i j : ℕ) : A →ₗ[K] K :=
  (lcoeff K j).comp (((lcoeff K[X] i).restrictScalars K).comp P.eval.toLinearMap)

theorem center {P : G.Point (Ring K)} (h0 : sample P 0 0 = 1) (p : A) :
    ((P.eval p).coeff 0).coeff 0 = G.ε p := by
  rw [← test_zero,← Point.extend_eval]
  change (sample P 0 0).eval p = _
  rw [h0,Point.one_eval,Algebra.algebraMap_self_apply]

def tangent (h0 : sample P 0 0 = 1) (hn : 0 < i+j) (hf : Flat P (i+j)) : G.lie :=
  ⟨Dual.ofLin G (component P i j),by
    intro x y
    change ((P.eval (x*y)).coeff i).coeff j =
      G.ε x * ((P.eval y).coeff i).coeff j + G.ε y * ((P.eval x).coeff i).coeff j
    rw [map_mul,coeff_product hn (hf x),center h0,center h0]⟩

def Equivariant (F : G.Flag) (a b : F.P) (P : G.Point (Ring K)) : Prop :=
  ∀ t x y, F.T.τ t * sample P x y * (F.T.τ t)⁻¹ =
    sample P ((character a t : K)*x) ((character b t : K)*y)

variable [Infinite K]

theorem tangent_weight (h : Equivariant F a b P) (h0 : sample P 0 0 = 1)
    (hn : 0 < i+j) (hf : Flat P (i+j)) :
    F.T.Weight ((i : ℤ) • a + (j : ℤ) • b) (tangent h0 hn hf) := by
  intro t
  apply Subtype.ext
  apply Dual.ext
  intro p
  rw [localAd,Hom.tangent_apply]
  change ((P.eval ((conjugate (F.T.τ t)⁻¹).pull p)).coeff i).coeff j =
    (character _ t : K) * ((P.eval p).coeff i).coeff j
  rw [character_add,character_smul,character_smul,zpow_natCast,zpow_natCast,
    Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  apply test_scaling
  intro x y
  change ((conjugate (F.T.τ t)⁻¹).point (sample P x y)).eval p =
    (sample P _ _).eval p
  rw [conjugate_point]
  change ((F.T.τ t)⁻¹⁻¹ * sample P x y * (F.T.τ t)⁻¹).eval p = _
  rw [inv_inv,h t x y]

theorem flat_all (h : Equivariant F a b P) (h₁ : ∀ x, sample P x 0 = 1)
    (h₂ : ∀ y, sample P 0 y = 1)
    (hz : ∀ i j : ℕ, 0 < i → 0 < j → ∀ v : G.lie,
      F.T.Weight ((i : ℤ) • a + (j : ℤ) • b) v → v = 0) (k : ℕ) : Flat P k := by
  induction k with
  | zero => exact fun _ _ _ _ he => (Nat.not_lt_zero _ he).elim
  | succ n ih =>
    intro p i j hn he
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ he) with hl|hl
    · exact ih p i j hn hl
    by_cases hi : i = 0
    · subst i
      apply vanish_axis' (c := (1 : G.Point K).eval p) _ (by omega)
      exact fun y => congrArg (fun g : G.Point K => g.eval p) (h₂ y)
    by_cases hj : j = 0
    · subst j
      apply vanish_axis (c := (1 : G.Point K).eval p) _ (by omega)
      exact fun x => congrArg (fun g : G.Point K => g.eval p) (h₁ x)
    have hf : Flat P (i+j) := hl.symm ▸ ih
    have e := hz i j (by omega) (by omega) _ (tangent_weight h (h₁ 0) hn hf)
    exact congrArg (fun v : G.lie => v.val.lin p) e

theorem constant (h : Equivariant F a b P) (h₁ : ∀ x, sample P x 0 = 1)
    (h₂ : ∀ y, sample P 0 y = 1)
    (hz : ∀ i j : ℕ, 0 < i → 0 < j → ∀ v : G.lie,
      F.T.Weight ((i : ℤ) • a + (j : ℤ) • b) v → v = 0) : P = 1 := by
  apply Point.ext
  apply AlgHom.ext
  intro p
  rw [Point.one_eval]
  change P.eval p = C (C (G.ε p))
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_C]
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl,coeff_C]
    by_cases hj : j = 0
    · subst j
      rw [ite_eq_left rfl,center (h₁ 0)]
    · rw [ite_eq_right hj]
      exact flat_all h h₁ h₂ hz _ p 0 j (by omega) (Nat.lt_succ_self _)
  · rw [ite_eq_right hi,coeff_zero]
    exact flat_all h h₁ h₂ hz _ p i j (by omega) (Nat.lt_succ_self _)

end
end CharTwo.AffineGroup.TwoJet
