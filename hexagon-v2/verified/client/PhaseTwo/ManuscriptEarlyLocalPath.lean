import PhaseTwo.ManuscriptEarlyLocalData
import CharTwo.SymbolRationalPath

/-! # Evaluating rational paths in the local ring -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Path
open Polynomial CharTwo.AffineGroup.OrbitRank
variable {w : B} {a b : B} {f g : K → K}

/-- A rational function regular at zero, evaluated at the chosen element. -/
def Value (w : B) (f : K → K) (a : B) : Prop :=
  ∃ p d : K[X], d.eval 0 ≠ 0 ∧ (∀ t, d.eval t * f t = p.eval t) ∧
    aeval w d * a = aeval w p

theorem Value.constant (w : B) (a : K) : Value w (fun _ : K => a) (algebraMap K B a) :=
  ⟨C a,1,by simp,fun t => by simp,by rw [map_one,one_mul,aeval_C]⟩

theorem Value.add (h : Value w f a) (k : Value w g b) : Value w (fun t => f t + g t) (a+b) := by
  obtain ⟨p,d,hd,hf,ha⟩ := h
  obtain ⟨r,e,he,hg,hb⟩ := k
  refine ⟨p*e + d*r,d*e,by rw [eval_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · intro t
    rw [eval_mul,eval_add,eval_mul,eval_mul,← hf,← hg]
    ring
  · rw [map_mul,map_add,map_mul,map_mul,← ha,← hb]
    ring

theorem Value.mul (h : Value w f a) (k : Value w g b) : Value w (fun t => f t * g t) (a*b) := by
  obtain ⟨p,d,hd,hf,ha⟩ := h
  obtain ⟨r,e,he,hg,hb⟩ := k
  refine ⟨p*r,d*e,by rw [eval_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · intro t
    rw [eval_mul,eval_mul,← hf,← hg]
    ring
  · rw [map_mul,map_mul,← ha,← hb]
    ring

variable {q : B →ₐ[K] K} (hq : ∀ x, q x ≠ 0 → IsUnit x) (hw : q w = 0)

include hw in
theorem aeval_residue (p : K[X]) : q (aeval w p) = p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,eval_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,map_mul,map_pow,hw,
      q.commutes,Algebra.algebraMap_self_apply,eval_mul,eval_C,eval_pow,eval_X]

include hw hq in
theorem Value.unique [Infinite K] (h : Value w f a) (k : Value w f b) : a = b := by
  obtain ⟨p,d,hd,hf,ha⟩ := h
  obtain ⟨r,e,he,hg,hb⟩ := k
  have h : p*e = d*r := by
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,← hf,← hg]
    ring
  have hd' := hq (aeval w d) (by rw [aeval_residue hw]; exact hd)
  have he' := hq (aeval w e) (by rw [aeval_residue hw]; exact he)
  apply (hd'.mul he').mul_right_inj.mp
  have hh := congrArg (aeval w) h
  rw [map_mul,map_mul,← ha,← hb] at hh
  calc
    _ = aeval w d * a * aeval w e := by ring
    _ = _ := by rw [hh,mul_assoc]

include hw hq in
theorem realize [CharP K 2] {a b : K} (h : Symbol.RationalPath.First f a b) :
    ∃ y : B, Value w f y ∧ q y = a ∧
      ∀ v : tangentSpace q, v.val y = v.val w * b := by
  obtain ⟨p,d,hd,hp,hf⟩ := h
  have hd' := hq (aeval w d) (by rw [aeval_residue hw]; exact hd)
  obtain ⟨r,hr⟩ := hd'.exists_right_inv
  let x := aeval w p * r
  have hx : q x = b := by
    have h' := congrArg q hr
    rw [map_mul,map_one,aeval_residue hw] at h'
    rw [show x = _ from rfl,map_mul,aeval_residue hw,hp,mul_right_comm,h',one_mul]
  refine ⟨algebraMap K B a + w*x,⟨C a * d + X * p,d,hd,?_,?_⟩,?_,?_⟩
  · intro t
    have ht := hf t
    rw [pow_one,mul_sub] at ht
    rw [eval_add,eval_mul,eval_mul,eval_C,eval_X,← ht,mul_comm a,add_comm,sub_add_cancel]
  · rw [map_add,map_mul,map_mul,aeval_C,aeval_X,show x = _ from rfl,mul_add,
      mul_comm (aeval w d) (algebraMap K B a)]
    congr 1
    rw [mul_left_comm,mul_left_comm (aeval w d),hr,mul_one]
  · rw [map_add,q.commutes,Algebra.algebraMap_self_apply,map_mul,hw,zero_mul,add_zero]
  · intro v
    rw [map_add,v.property,hw,zero_mul,zero_add,hx,Algebra.algebraMap_eq_smul_one,
      map_smul,Germ.tangent_one,smul_zero,zero_add,mul_comm]

end Path

end
end PhaseTwo.Manuscript.Local
