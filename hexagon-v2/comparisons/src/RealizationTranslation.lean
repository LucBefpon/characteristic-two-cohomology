import RealizationRational
import CharTwo.SymbolBiaction
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! # Removing denominators by the two group translations

First clear a common denominator for every translate of a given
function. Translate back and use the antipode on the second variable
of the coproduct of the denominator. Two linear projections allow the
calculation without choosing independent tensor factors.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
open Algebra.TensorProduct
variable {R : Subalgebra L B}

theorem common_denominators [IsDomain B] (rat : ∀ b : B, ∃ d ∈ R, d ≠ 0 ∧ d*b ∈ R)
    (S : Finset (B × B)) : ∃ d ∈ R, d ≠ 0 ∧ ∀ i ∈ S, d*i.1 ∈ R := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,R.one_mem,one_ne_zero,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨u,hu,hu',he⟩ := rat i.1
    obtain ⟨d,hd,hd',hf⟩ := ih
    refine ⟨d*u,R.mul_mem hd hu,mul_ne_zero hd' hu',fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_assoc];exact R.mul_mem hd he
    rw [mul_comm d,mul_assoc]
    exact R.mul_mem hu (hf _ hj)

theorem clear_orbit [IsDomain B] (rat : ∀ b : B, ∃ d ∈ R, d ≠ 0 ∧ d*b ∈ R)
    (a : B) (H : AffineGroup L B) :
    ∃ d ∈ R, d ≠ 0 ∧ ∀ g : H.Point L, d * H.regularR g a ∈ R := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (H.Δ a)
  obtain ⟨d,hd,hn,h⟩ := common_denominators rat S
  refine ⟨d,hd,hn,fun g => ?_⟩
  have he : H.regularR g a = ∑ i ∈ S, g.eval i.2 • i.1 := by
    change (H.generic * base B g).eval a = _
    rw [Point.mul_eval,hS,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [productMap_apply_tmul,mul_comm,Algebra.smul_def];rfl
  rw [he,Finset.mul_sum]
  refine R.sum_mem fun i hi => ?_
  rw [mul_smul_comm]
  exact R.smul_mem (h i hi) _

theorem product_expansion (sep : H.separating) {d : B}
    (h : ∀ g : H.Point L, H.regularL g d ∈ R) :
    ∃ (I : Type) (S : Finset I) (u v : I → B), (∀ i, v i ∈ R) ∧
      ∀ y : H.Point L, H.regularR y d = ∑ i ∈ S, y.eval (v i) • u i := by
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (H.Δ d)
  obtain ⟨p,hp⟩ := R.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P : B →ₗ[L] B := R.val.toLinearMap.comp p
  have fix (b : B) (hb : b ∈ R) : P b = b :=
    congrArg Subtype.val (LinearMap.congr_fun hp (⟨b,hb⟩ : R))
  refine ⟨B × B,S,Prod.fst,fun i => P i.2,fun i => (p i.2).property,fun y => ?_⟩
  apply sep
  intro x
  have e : H.regularL x⁻¹ d = ∑ i ∈ S, x.eval i.1 • i.2 := by
    apply sep
    intro z
    rw [← H.regular_apply,H.regular_left,inv_inv,H.regular_apply,Point.mul_eval,hS]
    simp only [map_sum,productMap_apply_tmul,map_smul,smul_eq_mul]
  have ee := congrArg y.eval ((fix _ (h x⁻¹)).symm.trans (congrArg P e))
  rw [← H.regular_apply,H.regular_left,inv_inv] at ee
  rw [← H.regular_apply,H.regular_right]
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using ee

theorem no_denominator (sep : H.separating)
    (right : ∀ (g : H.Point L) (b : B), b ∈ R → H.regularR g b ∈ R)
    (inv : ∀ b ∈ R, H.σ b ∈ R) {a d : B} (hd : d ∈ R) (hn : d ≠ 0)
    (h : ∀ g : H.Point L, d * H.regularR g a ∈ R) : a ∈ R := by
  have left (g : H.Point L) : H.regularL g d ∈ R := by
    have e := inv _ (right g _ (inv _ hd))
    rwa [H.regular_inv',H.involutive] at e
  obtain ⟨I,S,u,v,hv,he⟩ := product_expansion sep left
  obtain ⟨p,hp⟩ := R.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P : B →ₗ[L] B := R.val.toLinearMap.comp p
  have fix (b : B) (hb : b ∈ R) : P b = b :=
    congrArg Subtype.val (LinearMap.congr_fun hp (⟨b,hb⟩ : R))
  have hh (g : H.Point L) : H.regularR g d * a = ∑ i ∈ S, g.eval (v i) • P (u i*a) := by
    have hm := right g _ (h g⁻¹)
    have mul (x y : B) : H.regularR g (x*y) = H.regularR g x * H.regularR g y :=
      map_mul (H.rightPull g) x y
    rw [mul,← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at hm
    refine (fix _ hm).symm.trans ?_
    rw [he,Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul]
  obtain ⟨z,hz⟩ : ∃ z : H.Point L, z.eval d ≠ 0 := by
    by_contra! hz
    exact hn (sep fun z => (hz z).trans (map_zero z.eval).symm)
  have hx : z.eval d • a = ∑ i ∈ S, H.σ (H.regularR z (v i)) * P (u i*a) := by
    apply sep
    intro x
    have eq := congrArg x.eval (hh (x⁻¹*z))
    rw [map_mul,← H.regular_apply,H.regular_right,mul_inv_cancel_left,H.regular_apply] at eq
    rw [map_smul,smul_eq_mul,eq,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,map_mul x.eval,← Point.inv_eval,← H.regular_apply (H.regularR z (v i)),H.regular_right]
    rfl
  have hm : z.eval d • a ∈ R := by
    rw [hx]
    exact R.sum_mem fun i _ => R.mul_mem (inv _ (right z _ (hv i))) (p _).property
  simpa only [inv_smul_smul₀ hz] using R.smul_mem hm (z.eval d)⁻¹

theorem separating_subalgebra [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
    (H : AffineGroup L B) (h : ∀ x y : B →ₐ[L] L, (∀ b ∈ R, x b = y b) → x = y)
    (right : ∀ (g : H.Point L) (b : B), b ∈ R → H.regularR g b ∈ R)
    (inv : ∀ b ∈ R, H.σ b ∈ R) : R = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨d,hd,hn,he⟩ := clear_orbit (rational_generation h) a H
  exact no_denominator H.separating_of_reduced right inv hd hn he

#print axioms no_denominator
#print axioms separating_subalgebra
end PhaseTwo.Manuscript.Forms.Comparison
