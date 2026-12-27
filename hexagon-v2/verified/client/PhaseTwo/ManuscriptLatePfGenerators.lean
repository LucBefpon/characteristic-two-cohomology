import PhaseTwo.ManuscriptLatePfMinimal
import CharTwo.VertexMatrixConeJets

/-! # Corollary 12.2, minimality of all surviving generators

A dual-number point in each coordinate direction separates that
generator from the subalgebra of all the others.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable [CharP K 2]
open MvPolynomial (X aeval)
variable {a b : Fin n}
open CharTwo.AffineGroup.DualTest CharTwo.Symbol.Jets

def tangent (K : Type) [Field K] (a : Fin n) (x : Var a → K) :
    Polys K n →ₐ[K] Trunc K 2 :=
  (cut K 2).comp ((Polynomial.mapAlgHom ((aeval x).comp (substitute K a))).comp (stretch K n))

theorem tangent_zero (a : Fin n) (x : Var a → K) :
    presentation K n ≤ RingHom.ker (tangent K a x).toRingHom := by
  rw [minimal_sufficient a,family_test]
  intro q _
  change tangent K a x (equation K q) = 0
  simp only [tangent,AlgHom.comp_apply,stretch_eqn,Polynomial.coe_mapAlgHom,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,AlgHom.coe_toRingHom]
  by_cases hd : 2 ≤ degree q
  · rw [map_mul,map_pow]
    have hz : (cut K 2 Polynomial.X)^2 = (0 : Trunc K 2) := by
      rw [pow_two]
      exact epsilon_square K
    rw [pow_eq_zero_of_le hd hz,mul_zero]
  have he : q = traceEq n (one_le a) := by
    cases q with
    | vec _ | mat _ _ _ => exact False.elim (hd le_rfl)
    | coeff s hs _ =>
      change ¬2 ≤ s at hd
      have : s = 1 := by omega
      subst s
      rfl
  rw [he,sub_trace,map_zero,map_zero,zero_mul,map_zero]

def atTangent (K : Type) [Field K] [CharP K 2] (a : Fin n) (x : Var a → K) :
    AlgebraOf K n →ₐ[K] Trunc K 2 :=
  Ideal.Quotient.liftₐ (presentation K n) (tangent K a x) (tangent_zero a x)

theorem tangent_apply (a : Fin n) (x : Var a → K) (i : Var a) :
    atTangent K a x (generators K a i) = cut K 2 (Polynomial.X * Polynomial.C (x i)) := by
  change tangent K a x (inject K a (X i)) = _
  rw [inject,MvPolynomial.aeval_X]
  simp only [tangent,AlgHom.comp_apply,stretch_X,Polynomial.coe_mapAlgHom,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,AlgHom.coe_toRingHom,sub_kept i.property,MvPolynomial.aeval_X]

theorem minimal_generators (a : Fin n) (i : Var a) :
    generators K a i ∉ Algebra.adjoin K (generators K a '' {j | j ≠ i}) := by
  let x (j : Var a) : K := if j = i then 1 else 0
  let y (_ : Var a) : K := 0
  let u := atTangent K a x
  let w := atTangent K a y
  have eq (b : AlgebraOf K n) (hb : b ∈ Algebra.adjoin K (generators K a '' {j | j ≠ i})) :
      u b = w b := by
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨j,hj,rfl⟩ := hb
      have he : x j = y j := ite_eq_right hj
      rw [show u = _ from rfl,tangent_apply,show w = _ from rfl,tangent_apply,he]
    | algebraMap k => rw [AlgHom.commutes,AlgHom.commutes]
    | add b c _ _ hb hc => rw [map_add,map_add,hb,hc]
    | mul b c _ _ hb hc => rw [map_mul,map_mul,hb,hc]
  intro hi
  have he := eq _ hi
  dsimp only [u,w] at he
  rw [tangent_apply,tangent_apply,show x i = 1 from ite_eq_left rfl,
    show y i = 0 from rfl,map_zero,map_one,mul_zero,mul_one,map_zero] at he
  have hs := congrArg (slope K K) he
  rw [slope_cut,Polynomial.coeff_X_one,map_zero] at hs
  exact one_ne_zero hs

end
end PhaseTwo.ManuscriptLate.Pf
