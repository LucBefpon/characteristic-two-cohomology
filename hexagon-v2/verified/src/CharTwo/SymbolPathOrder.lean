import CharTwo.SymbolCascadeCommute
import CharTwo.CascadeTangent

/-!
# Torus-equivariant curves and their first nonzero jet

A polynomial curve through the identity with all positive coefficients
below order n zero yields a tangent functional in order n. The leading
term is additive under products of curves, and the torus character
of the functional is n times that of the parameter.
-/
namespace CharTwo.AffineGroup.Flag.Path
open Polynomial CharTwo.Lattice Algebra.TensorProduct Point
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag}
  {P Q : G.Point K[X]} {n : ℕ} {a : F.P}

structure Scaled (F : G.Flag) (a : F.P) (P : G.Point K[X]) : Prop where
  center : specializeAt 0 P = 1
  scaling : ∀ t x, F.T.τ t * specializeAt x P * (F.T.τ t)⁻¹ =
    specializeAt ((character a t : K)*x) P

def Flat (P : G.Point K[X]) (n : ℕ) : Prop :=
  ∀ z : A, ∀ i : ℕ, 0 < i → i < n → (P.eval z).coeff i = 0

theorem Scaled.mul (h : Scaled F a P) (k : Scaled F a Q) : Scaled F a (P*Q) where
  center := by rw [map_mul,h.center,k.center,one_mul]
  scaling t x := by
    rw [map_mul,map_mul,← h.scaling,← k.scaling]
    simp only [mul_assoc,inv_mul_cancel_left]

theorem Scaled.zero (h : Scaled F a P) (z : A) : (P.eval z).coeff 0 = G.ε z := by
  rw [coeff_zero_eq_eval_zero,← specializeAt_eval,h.center,Point.one_eval,Algebra.algebraMap_self_apply]

theorem coeff_pair {p q : K[X]} (hn : 0 < n)
    (hp : ∀ i, 0 < i → i < n → p.coeff i = 0) :
    (p*q).coeff n = p.coeff n * q.coeff 0 + p.coeff 0 * q.coeff n := by
  have hd : (n,0) ∈ Finset.antidiagonal n := by simp
  rw [coeff_mul,← Finset.add_sum_erase _ _ hd,Finset.sum_eq_single (0,n)]
  · rintro ⟨i,j⟩ hij he
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hij
    simp only [Finset.mem_antidiagonal] at hs
    simp only [ne_eq,Prod.mk.injEq] at hne he
    rw [hp i (by omega) (by omega),zero_mul]
  · exact fun h => (h (by simp [hn.ne,hn.ne'])).elim

theorem Scaled.product_coeff (h : Scaled F a P) (k : Scaled F a Q) (hn : 0 < n)
    (hp : Flat P n) (z : A) :
    ((P*Q).eval z).coeff n = (P.eval z).coeff n + (Q.eval z).coeff n := by
  suffices ((P*Q).eval z).coeff n =
      ((P*1).eval z).coeff n + ((1*Q).eval z).coeff n by simpa only [mul_one,one_mul]
  rw [Point.mul_eval,Point.mul_eval,Point.mul_eval]
  generalize G.Δ z = s
  induction s using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,coeff_add,hx,hy]
    exact add_add_add_comm _ _ _ _
  | tmul x y =>
    rw [productMap_apply_tmul,productMap_apply_tmul,productMap_apply_tmul,
      coeff_pair hn (hp x),k.zero,h.zero,Point.one_eval,Point.one_eval,
      Polynomial.algebraMap_eq,coeff_mul_C,coeff_C_mul]

def tangent (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n) : G.lie :=
  ⟨Dual.ofLin G ((lcoeff K n).comp P.eval.toLinearMap),by
    intro x y
    change (P.eval (x*y)).coeff n = G.ε x * (P.eval y).coeff n + G.ε y * (P.eval x).coeff n
    rw [map_mul,coeff_pair hn (hf x),h.zero,h.zero,mul_comm _ (G.ε y),add_comm]⟩

theorem tangent_apply (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n) (z : A) :
    (tangent h hn hf).val.lin z = (P.eval z).coeff n := rfl

theorem tangent_weight [Infinite K] (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n) :
    F.T.Weight ((n : ℤ) • a) (tangent h hn hf) := by
  intro t
  apply Subtype.ext
  apply Dual.ext
  intro z
  let g := F.T.τ t
  have he : P.eval ((conjugate g⁻¹).pull z) = (P.eval z).comp (C (character a t : K) * X) := by
    apply Polynomial.funext
    intro x
    rw [eval_comp,eval_mul,eval_C,eval_X,← specializeAt_eval,← specializeAt_eval]
    change ((conjugate g⁻¹).point (specializeAt x P)).eval z = _
    rw [conjugate_point]
    change (g⁻¹⁻¹ * specializeAt x P * g⁻¹).eval z = _
    rw [inv_inv]
    exact congrArg (fun u : G.Point K => u.eval z) (h.scaling t x)
  rw [localAd,Hom.tangent_apply,tangent_apply,he,comp_C_mul_X_coeff,
    character_smul,zpow_natCast,Units.val_pow_eq_pow_val,mul_comm]
  rfl

end
end CharTwo.AffineGroup.Flag.Path
