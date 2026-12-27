import PhaseTwo.ManuscriptEarlyLocalGerm
import CharTwo.Evaluation

/-! # The square-zero derivation on the local ring of cochains -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Germ
variable [IsDomain A] [CharP K 2] (p : A →ₐ[K] K) (D : Differential K A)

theorem exists_diff (x : RingAt p) :
    ∃ y : RingAt p, ∀ d a, p d = 1 → η p d ^ 2 * x = η p a →
      η p d ^ 2 * y = η p (D.d a) := by
  obtain ⟨e,b,he,hb⟩ := numerator p x
  have hu := (η_unit p (show p e ≠ 0 by rw [he]; exact one_ne_zero)).pow 2
  obtain ⟨r,hr⟩ := hu.exists_right_inv
  refine ⟨r * η p (D.d b),?_⟩
  intro d a _ ha
  have h : e^2 * a = d^2 * b := by
    apply η_injective p
    rw [map_mul,map_pow,map_mul,map_pow,← ha,← hb,mul_left_comm]
  have h' := congrArg (η p) (congrArg D.d h)
  rw [D.sq_mul,D.sq_mul,map_mul,map_pow,map_mul,map_pow] at h'
  apply hu.mul_right_inj.mp
  rw [h',mul_left_comm,← mul_assoc (η p e ^ 2),hr,one_mul]

def diffFun (x : RingAt p) := (exists_diff p D x).choose

theorem diff_spec {x : RingAt p} {d a : A} (hd : p d = 1)
    (ha : η p d ^ 2 * x = η p a) : η p d ^ 2 * diffFun p D x = η p (D.d a) :=
  (exists_diff p D x).choose_spec d a hd ha

theorem diff_base (a : A) : diffFun p D (η p a) = η p (D.d a) := by
  have h := diff_spec p D (x := η p a) (a := a) (map_one p) (by rw [map_one,one_pow,one_mul])
  rwa [map_one,one_pow,one_mul] at h

omit [IsDomain A] [CharP K 2] in
theorem cancel_square {d : A} (hd : p d = 1) {u v : RingAt p} :
    η p d ^ 2 * u = η p d ^ 2 * v ↔ u = v :=
  ((η_unit p (show p d ≠ 0 by rw [hd]; exact one_ne_zero)).pow 2).mul_right_inj

theorem diff_add (x y : RingAt p) : diffFun p D (x+y) = diffFun p D x + diffFun p D y := by
  obtain ⟨d,a,hd,ha⟩ := common p (fun t : Bool => if t then x else y)
  have hx : η p d ^ 2 * x = η p (a true) := ha true
  have hy : η p d ^ 2 * y = η p (a false) := ha false
  have h : η p d ^ 2 * (x+y) = η p (a true + a false) := by rw [mul_add,hx,hy,map_add]
  apply (cancel_square p hd).mp
  rw [diff_spec p D hd h,map_add,map_add,mul_add,diff_spec p D hd hx,diff_spec p D hd hy]

theorem diff_mul (x y : RingAt p) :
    diffFun p D (x*y) = x * diffFun p D y + y * diffFun p D x := by
  obtain ⟨d,a,hd,hx⟩ := numerator p x
  obtain ⟨e,b,he,hy⟩ := numerator p y
  have hde : p (d*e) = 1 := by rw [map_mul,hd,he,one_mul]
  have h : η p (d*e)^2 * (x*y) = η p (a*b) := by
    rw [map_mul,mul_pow,map_mul,← hx,← hy]
    ring
  apply (cancel_square p hde).mp
  rw [diff_spec p D hde h,D.product,map_add,map_mul,map_mul,← hx,← hy,
    ← diff_spec p D he hy,← diff_spec p D hd hx,map_mul,mul_pow]
  ring

def differential : Differential K (RingAt p) where
  d := {
    toFun := diffFun p D
    map_add' := diff_add p D
    map_smul' := by
      intro c x
      change diffFun p D (c • x) = c • diffFun p D x
      rw [Algebra.smul_def,Algebra.smul_def,← (η p).commutes,diff_mul,diff_base,
        Derivation.map_algebraMap,map_zero,mul_zero,add_zero]
    map_one_eq_zero' := by
      change diffFun p D 1 = 0
      rw [← map_one (η p),diff_base,Derivation.map_one_eq_zero,map_zero]
    leibniz' := fun x y => diff_mul p D x y }
  sq x := by
    obtain ⟨d,a,hd,ha⟩ := numerator p x
    change diffFun p D (diffFun p D x) = _
    apply (cancel_square p hd).mp
    rw [diff_spec p D hd (diff_spec p D hd ha),D.sq,map_zero,mul_zero]

theorem differential_base (a : A) :
    (differential p D).d (η p a) = η p (D.d a) := diff_base p D a

theorem differential_eval (hp : ∀ a, p (D.d a) = 0) (x : RingAt p) :
    eval p ((differential p D).d x) = 0 := by
  obtain ⟨d,a,hd,ha⟩ := numerator p x
  have h := congrArg (eval p) (diff_spec p D hd ha)
  rw [map_mul,map_pow,eval_η,hd,one_pow,one_mul,eval_η,hp] at h
  exact h

end Germ

end
end PhaseTwo.Manuscript.Local
