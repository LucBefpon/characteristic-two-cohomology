import PhaseTwo.ManuscriptLateSpinContract
import PhaseTwo.ManuscriptLateSpinDerivative
import PhaseTwo.ManuscriptLateSpinCoprime

/-! # Corollary 12.4, divisibility by the denominator on the frame

Differentiating a squared relation yields divisibility after multiplication
by each slope. Rank one gives a unit slope. Starting at rank two, two
independent parameters separate the slopes and remove these factors.
-/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite

open Polynomial

def parameter (K : Type) [Field K] (n r : ℕ) (alt : Bool) :=
  proj K n r alt (quadratic (spGenP K n) (spGenV K n))

theorem eval_quadratic [Algebra K R] (ha : Alternating P) (v : Vec n R) :
    evaluation K P v (quadratic (spGenP K n) (spGenV K n)) = quadratic P v := by
  have h := quadratic_map (spGenP K n) (spGenV K n) (evaluation K P v).toRingHom
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Pf.eval_p ha,Pf.eval_v] at h
  exact h

variable [CharP K 2] [IsAlgClosed K]

theorem parameter_eval [Algebra K R] [CharP R 2] (g : Sp.Mat n R) (r : ℕ) (alt : Bool) :
    Sp.evaluate K g (pull K n r alt (parameter K n r alt)) = value g r alt := by
  change Sp.evaluate K g (sample (generic K n) r alt _) = _
  rw [← AlgHom.comp_apply,eval_sample]
  exact eval_quadratic (part_alt _ _) _

omit [CharP K 2] [IsAlgClosed K] in
theorem specialize_eval [Algebra K R] [CharP R 2] (g : Sp.Mat n R) (i : Fin n)
    (z : Sp.Coord K n) : (Sp.evaluate K (deform g i) z).eval 0 = Sp.evaluate K g z := by
  let p : R[X] →ₐ[K] R := { evalRingHom 0 with
    commutes' := fun c => show Polynomial.eval 0 (C (algebraMap K R c)) = _ from eval_C }
  have h : p.comp (Sp.evaluate K (deform g i)) = Sp.evaluate K g := by
    apply Sp.hom_ext
    intro a b
    rw [AlgHom.comp_apply,Sp.eval_entry,Sp.eval_entry]
    exact congrArg (fun m : Sp.Mat n R => m.val a b) (specialize g i)
  change (Sp.evaluate K (deform g i) z).eval 0 = _
  exact DFunLike.congr_fun h z

theorem linear_coeff (x y : R[X]) :
    (x*y).coeff 1 = x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 := by
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_succ]
  simp

theorem square_coeff [CharP R 2] (x : R[X]) : (x^2).coeff 1 = 0 := by
  rw [pow_two,linear_coeff,mul_comm,CharTwo.add_self_eq_zero]

theorem derivative [Algebra K R] [CharP R 2] (g : Sp.Mat n R) (i : Fin n)
    {a b h z : Locus K n r alt} (he : a^2 + b^2 * parameter K n r alt = h^2*z) :
    (Sp.evaluate K g (pull K n r alt h))^2 ∣
      (Sp.evaluate K g (pull K n r alt b))^2 * slope g r alt i := by
  have hm := congrArg (fun y => (Sp.evaluate K (deform g i) (pull K n r alt y)).coeff 1) he
  simp only [map_add,map_mul,map_pow,parameter_eval,coeff_add,linear_coeff,square_coeff,
    value_coeff,zero_mul,add_zero,zero_add,coeff_zero_eq_eval_zero,eval_pow,specialize_eval] at hm
  exact ⟨_,hm⟩

theorem divisibility [Algebra K R] [CharP R 2] [IsDomain R] (g : Sp.Mat n R)
    (hr : 1 ≤ r) (hn : r ≤ n) (heven : alt = true → Even r)
    {a b h z : Locus K n r alt} (he : a^2 + b^2 * parameter K n r alt = h^2*z) :
    (Sp.evaluate K g (pull K n r alt h))^2 ∣ (Sp.evaluate K g (pull K n r alt b))^2 := by
  let i : Fin n := ⟨0,by omega⟩
  by_cases h1 : r = 1
  · have ho : alt = false := by
      cases alt
      · rfl
      obtain ⟨k,hk⟩ := heven rfl
      omega
    have ha : (edge n r R).col i = 0 := by
      ext j
      simp only [Matrix.col_apply,edge,Matrix.of_apply,Pi.zero_apply]
      split_ifs <;> first | rfl | exfalso;simp only [i,ne_eq,Fin.ext_iff] at *;omega
    have hs : slope g r alt i = 1 := by
      rw [slope,along,ha,Matrix.mulVec_zero,quad_zero,ho]
      simp [mark,Sp.units,i,h1]
    simpa only [hs,mul_one] using derivative g i he
  let j : Fin n := ⟨1,by omega⟩
  have hi : i.val < r := by change 0 < r;omega
  have hj : j.val < r := by change 1 < r;omega
  have hij : i ≠ j := by simp [i,j,Fin.ext_iff]
  let g₁ := deform g i
  let g₂ := deform g₁ j
  have hh := derivative g₂ j he
  rw [show g₂ = _ from rfl,slope_same] at hh
  exact two_parameters (slope_other g alt hi hj hij)
    (slope_other g₁ alt hj hi hij.symm)
    (by rw [eval_pow,specialize_eval,eval_pow,specialize_eval])
    (by rw [eval_pow,specialize_eval,eval_pow,specialize_eval]) hh (derivative g₂ i he)

end
end PhaseTwo.ManuscriptLate.Spin
