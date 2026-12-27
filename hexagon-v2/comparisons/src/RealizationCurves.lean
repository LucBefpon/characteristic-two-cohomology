import RealizationTangent
import CharTwo.SymbolPathOrder
import CharTwo.LocalTorusCell
import Mathlib.Algebra.Polynomial.Taylor

/-! # Polynomial curves before a flag is chosen

A first nonvanishing coefficient gives an actual subgroup tangent.
Along an additive curve, preservation of an arbitrary vanishing ideal
by the right invariant field implies stability of its zero set.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.Lattice Polynomial Point
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}

theorem polynomialPoint [Infinite L] (f : L → H.Point L)
    (reg : ∀ b, ∃ p : L[X], ∀ t, p.eval t = (f t).eval b) :
    ∃ P : H.Point L[X], ∀ t, specializeAt t P = f t := by
  choose p hp using reg
  let P : H.Point L[X] :=
    ⟨{ toFun := p
       map_one' := Polynomial.funext fun t => by rw [hp,map_one,eval_one]
       map_mul' := fun b c => Polynomial.funext fun t => by rw [hp,map_mul,eval_mul,hp,hp]
       map_zero' := Polynomial.funext fun t => by rw [hp,map_zero,eval_zero]
       map_add' := fun b c => Polynomial.funext fun t => by rw [hp,map_add,eval_add,hp,hp]
       commutes' := fun c => Polynomial.funext fun t => by
         rw [hp,AlgHom.commutes,Algebra.algebraMap_self_apply,Polynomial.algebraMap_eq,eval_C] }⟩
  refine ⟨P,fun t => Point.ext (AlgHom.ext fun b => ?_)⟩
  rw [specializeAt_eval]
  exact hp b t

variable {P : H.Point L[X]} {n : ℕ}

def jet (h : specializeAt 0 P = 1) (hn : 0 < n) (hf : Flag.Path.Flat P n) : H.lie := by
  have h0 (z : B) : (P.eval z).coeff 0 = H.ε z := by
    rw [coeff_zero_eq_eval_zero,← specializeAt_eval,h,Point.one_eval,Algebra.algebraMap_self_apply]
  refine ⟨Dual.ofLin H ((lcoeff L n).comp P.eval.toLinearMap),?_⟩
  intro x y
  change (P.eval (x*y)).coeff n = H.ε x * (P.eval y).coeff n + H.ε y * (P.eval x).coeff n
  rw [map_mul,Flag.Path.coeff_pair hn (hf x),h0,h0,mul_comm _ (H.ε y),add_comm]

theorem jet_apply (h : specializeAt 0 P = 1) (hn : 0 < n) (hf : Flag.Path.Flat P n) (z : B) :
    (jet h hn hf).val.lin z = (P.eval z).coeff n := rfl

theorem jet_in [Infinite L] {J : Subgroup (H.Point L)} (h : specializeAt 0 P = 1) (hn : 0 < n)
    (hf : Flag.Path.Flat P n) (hm : ∀ t, specializeAt t P ∈ J) : jet h hn hf ∈ subgroupLie J := by
  intro z hz
  have he : P.eval z = 0 := Polynomial.funext fun t => by
    rw [← specializeAt_eval,hz _ (hm t),eval_zero]
  rw [jet_apply,he,coeff_zero]

theorem tangent_of_curve [Infinite L] {J : Subgroup (H.Point L)} (h : specializeAt 0 P = 1)
    (hm : ∀ t, specializeAt t P ∈ J) (h1 : specializeAt 1 P ≠ 1) :
    ∃ v ∈ subgroupLie J, v ≠ 0 := by
  classical
  have he : ∃ n : ℕ, 0 < n ∧ ∃ z, (P.eval z).coeff n ≠ 0 := by
    by_contra! hn
    apply h1
    rw [← h]
    apply Point.ext
    apply AlgHom.ext
    intro z
    have hc : P.eval z = C ((P.eval z).coeff 0) := by
      ext i
      cases i with
      | zero => rw [coeff_C_zero]
      | succ i => rw [hn _ (by omega),coeff_C,ite_eq_right (Nat.succ_ne_zero _)]
    rw [specializeAt_eval,specializeAt_eval,hc,eval_C,eval_C]
  obtain ⟨hn,z,hz⟩ := Nat.find_spec he
  have hf : Flag.Path.Flat P (Nat.find he) :=
    fun a i hi hl => by_contra fun hne => Nat.find_min he hl ⟨hi,a,hne⟩
  refine ⟨_,jet_in h hn hf hm,fun hv => hz ?_⟩
  rw [← jet_apply h hn hf,hv]
  rfl

def Preserves (S : Set (H.Point L)) (v : H.lie) : Prop :=
  ∀ b : B, (∀ g ∈ S, g.eval b = 0) → ∀ g ∈ S, g.eval (Cartier.field H v b) = 0

theorem additive_vanish [CharZero L] [Infinite L] (sep : H.separating) {v : H.lie}
    (h : specializeAt 0 P = 1)
    (add : ∀ x y, specializeAt (x+y) P = specializeAt x P * specializeAt y P)
    (hv : ∀ b, (P.eval b).coeff 1 = v.val.lin b)
    {S : Set (H.Point L)} (hs : Preserves S v) {g : H.Point L} (hg : g ∈ S)
    {b : B} (hb : ∀ g ∈ S, g.eval b = 0) (t : L) : (g * specializeAt t P).eval b = 0 := by
  let q (a : B) := P.eval (H.regularL g⁻¹ a)
  have he (a : B) (x : L) : (q a).eval x = (g * specializeAt x P).eval a := by
    unfold q
    rw [← specializeAt_eval,← H.regular_apply,H.regular_left,inv_inv,H.regular_apply]
  have hd (a : B) : q (Cartier.field H v a) = derivative (q a) := by
    apply Polynomial.funext
    intro x
    rw [he,← H.regular_apply,Cartier.value sep,← hv,← taylor_coeff_one]
    apply congrArg (fun p : L[X] => p.coeff 1)
    apply Polynomial.funext
    intro y
    rw [taylor_apply,eval_comp,eval_add,eval_X,eval_C,he,add_comm y x,add,
      ← specializeAt_eval,← H.regular_apply,H.regular_left,inv_inv,H.regular_apply,mul_assoc]
  have hc (k : ℕ) (a : B) (ha : ∀ g ∈ S, g.eval a = 0) : (q a).coeff k = 0 := by
    induction k generalizing a with
    | zero => rw [coeff_zero_eq_eval_zero,he,h,mul_one,ha _ hg]
    | succ k ih =>
      have hk := ih _ (hs a ha)
      rw [hd,coeff_derivative] at hk
      exact (mul_eq_zero.mp hk).resolve_right (by exact_mod_cast Nat.succ_ne_zero k)
  have hq : q b = 0 := by ext k;rw [hc k _ hb,coeff_zero]
  rw [← he,hq,eval_zero]

#print axioms tangent_of_curve
#print axioms additive_vanish
end PhaseTwo.Manuscript.Forms.Construction
