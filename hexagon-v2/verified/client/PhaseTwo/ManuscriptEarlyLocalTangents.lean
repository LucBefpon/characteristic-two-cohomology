import PhaseTwo.ManuscriptEarlyLocalGerm
import CharTwo.VertexOrbitRankTangent

/-! # Tangent vectors on the germ and the ambient affine variety -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Germ
open CharTwo.AffineGroup.OrbitRank

variable [CharP K 2]

theorem sq_rule (p : A →ₐ[K] K) (v : tangentSpace p) (b a : A) :
    v.val (b ^ 2 * a) = p b ^ 2 * v.val a := by
  have h : v.val (b^2) = 0 := by rw [pow_two,v.property,twice K]
  rw [v.property,h,mul_zero,add_zero,map_pow]

theorem tangent_one (p : A →ₐ[K] K) (v : tangentSpace p) : v.val 1 = 0 := by
  have h := v.property 1 1
  rwa [one_mul,twice K] at h

variable (p : A →ₐ[K] K) [IsDomain A] (v : tangentSpace p)

theorem slope_exists (x : RingAt p) :
    ∃ y : K, ∀ d a, p d = 1 → η p d ^ 2 * x = η p a → y = v.val a := by
  obtain ⟨e,b,he,hb⟩ := numerator p x
  refine ⟨v.val b,?_⟩
  intro d a hd ha
  have h : d^2 * b = e^2 * a := by
    apply η_injective p
    rw [map_mul,map_pow,map_mul,map_pow,← ha,← hb,mul_left_comm]
  have h' := congrArg v.val h
  rwa [sq_rule,sq_rule,hd,he,one_pow,one_mul,one_mul] at h'

def slope (x : RingAt p) := (slope_exists p v x).choose

theorem slope_spec {x : RingAt p} {d a : A} (hd : p d = 1)
    (ha : η p d ^ 2 * x = η p a) : slope p v x = v.val a :=
  (slope_exists p v x).choose_spec d a hd ha

theorem slope_base (a : A) : slope p v (η p a) = v.val a :=
  slope_spec p v (map_one p) (by rw [map_one,one_pow,one_mul])

omit [IsDomain A] [CharP K 2] in
theorem eval_spec {x : RingAt p} {d a : A} (hd : p d = 1)
    (ha : η p d ^ 2 * x = η p a) : eval p x = p a := by
  have h := congrArg (eval p) ha
  rwa [map_mul,map_pow,eval_η,eval_η,hd,one_pow,one_mul] at h

theorem slope_add (x y : RingAt p) : slope p v (x+y) = slope p v x + slope p v y := by
  obtain ⟨d,a,hd,ha⟩ := common p (fun t : Bool => if t then x else y)
  have hx : η p d ^ 2 * x = η p (a true) := ha true
  have hy : η p d ^ 2 * y = η p (a false) := ha false
  have h : η p d ^ 2 * (x+y) = η p (a true + a false) := by rw [mul_add,hx,hy,map_add]
  rw [slope_spec p v hd h,map_add,slope_spec p v hd hx,slope_spec p v hd hy]

theorem slope_mul (x y : RingAt p) :
    slope p v (x*y) = eval p x * slope p v y + eval p y * slope p v x := by
  obtain ⟨d,a,hd,hx⟩ := numerator p x
  obtain ⟨e,b,he,hy⟩ := numerator p y
  have hde : p (d*e) = 1 := by rw [map_mul,hd,he,one_mul]
  have h : η p (d*e)^2 * (x*y) = η p (a*b) := by
    rw [map_mul,mul_pow,map_mul,← hx,← hy]
    ring
  rw [slope_spec p v hde h,v.property,eval_spec p hd hx,eval_spec p he hy,
    slope_spec p v hd hx,slope_spec p v he hy]

def tangent : tangentSpace (eval p) :=
  ⟨{ toFun := slope p v
     map_add' := slope_add p v
     map_smul' := by
       intro c x
       change slope p v (c • x) = c * slope p v x
       have hc : v.val (algebraMap K A c) = 0 := by
         rw [Algebra.algebraMap_eq_smul_one,map_smul,tangent_one,smul_zero]
       rw [Algebra.smul_def,← (η p).commutes,slope_mul,slope_base,hc,mul_zero,add_zero,
         eval_η,p.commutes,Algebra.algebraMap_self_apply] }, slope_mul p v⟩

theorem tangent_base (a : A) : (tangent p v).val (η p a) = v.val a := slope_base p v a

omit [IsDomain A] in
theorem tangent_ext {v w : tangentSpace (eval p)} (h : ∀ a, v.val (η p a) = w.val (η p a)) : v = w := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨d,a,hd,ha⟩ := numerator p x
  have hh := h a
  rwa [← ha,sq_rule,sq_rule,eval_η,hd,one_pow,one_mul,one_mul] at hh

end Germ

end
end PhaseTwo.Manuscript.Local
