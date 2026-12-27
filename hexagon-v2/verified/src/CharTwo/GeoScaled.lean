import CharTwo.GeoTorsion
import CharTwo.SymbolPathUnique
import CharTwo.TangentPoints

/-!
# Leading coefficients over an arbitrary test algebra

The source of the path is the affine line over R. Conjugation by
odd torsion acts as a dilation of its parameter. Testing by all linear
functionals on R gives an ordinary tangent vector of the required weight,
even when R has nilpotents.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}


open Polynomial CharTwo.Lattice
variable {F : G.Flag} {d : F.Data} {a : F.P} {P Q : G.Point R[X]} {n : ℕ}


def atZero (K : Type) [Field K] [Algebra K R] : R[X] →ₐ[K] R :=
  (Polynomial.aeval (0 : R)).restrictScalars K

def stretch (K : Type) [Field K] [Algebra K R] (c : R) : R[X] →ₐ[K] R[X] :=
  (Polynomial.aeval (C c * X)).restrictScalars K

theorem atZero_apply (p : R[X]) : atZero K p = p.eval 0 := rfl
theorem stretch_apply (c : R) (p : R[X]) : stretch K c p = p.comp (C c * X) := rfl

structure Scaled (F : G.Flag) (a : F.P) (P : G.Point R[X]) : Prop where
  center : Point.extend (atZero K) P = 1
  scaling : ∀ t : OddPoint K F.rank,
    base R[X] (F.T.τ t.val) * P * (base R[X] (F.T.τ t.val))⁻¹ =
      Point.extend (stretch K (algebraMap K R (character a t.val : K))) P

def Flat (P : G.Point R[X]) (n : ℕ) : Prop :=
  ∀ z : A, ∀ i : ℕ, 0 < i → i < n → (P.eval z).coeff i = 0

theorem Scaled.mul (h : Scaled F a P) (k : Scaled F a Q) : Scaled F a (P*Q) where
  center := by rw [map_mul,h.center,k.center,one_mul]
  scaling t := by
    rw [map_mul,← h.scaling,← k.scaling]
    simp only [mul_assoc,inv_mul_cancel_left]

theorem Scaled.inverse (h : Scaled F a P) : Scaled F a P⁻¹ where
  center := by rw [map_inv,h.center,inv_one]
  scaling t := by rw [map_inv,← h.scaling,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc]

theorem Scaled.zero (h : Scaled F a P) (z : A) :
    (P.eval z).coeff 0 = algebraMap K R (G.ε z) := by
  rw [coeff_zero_eq_eval_zero,← atZero_apply (K := K),← extend_eval,h.center,Point.one_eval]

theorem coeff_pair {p q : R[X]} (hn : 0 < n)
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

theorem first_flat (P : G.Point R[X]) : Flat P 1 := fun _ _ hn hi => by omega

open Algebra.TensorProduct in
theorem Scaled.first_product (h : Scaled F a P) (k : Scaled F a Q) (z : A) :
    ((P*Q).eval z).coeff 1 = (P.eval z).coeff 1 + (Q.eval z).coeff 1 := by
  suffices ((P*Q).eval z).coeff 1 =
      ((P*1).eval z).coeff 1 + ((1*Q).eval z).coeff 1 by simpa only [mul_one,one_mul]
  rw [Point.mul_eval,Point.mul_eval,Point.mul_eval]
  generalize G.Δ z = s
  induction s using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,coeff_add,hx,hy]
    exact add_add_add_comm _ _ _ _
  | tmul x y =>
    rw [productMap_apply_tmul,productMap_apply_tmul,productMap_apply_tmul,
      coeff_pair (by decide) (first_flat P x),k.zero,h.zero,Point.one_eval,Point.one_eval,
      Polynomial.algebraMap_apply,Polynomial.algebraMap_apply,coeff_mul_C,coeff_C_mul]

def lead (P : G.Point R[X]) (n : ℕ) : A →ₗ[K] R :=
  ((lcoeff R n).restrictScalars K).comp P.eval.toLinearMap

theorem Scaled.derives (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n) :
    DerivesAt (1 : G.Point R) (lead P n) := by
  intro x y
  change (P.eval (x*y)).coeff n = (1 : G.Point R).eval x * (P.eval y).coeff n +
    (1 : G.Point R).eval y * (P.eval x).coeff n
  rw [map_mul,coeff_pair hn (hf x),h.zero,h.zero,one_eval,one_eval,mul_comm _ (algebraMap K R (G.ε y)),add_comm]

def tangent (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n) (u : R →ₗ[K] K) : G.lie :=
  ⟨Dual.ofLin G (u.comp (lead P n)), (h.derives hn hf).specialize u⟩

theorem tangent_apply (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n) (u : R →ₗ[K] K) (z : A) :
    (tangent h hn hf u).val.lin z = u ((P.eval z).coeff n) := rfl

variable [Algebra.FiniteType K A] [IsAlgClosed K] [CharP K 2]

theorem tangent_weight (h : Scaled F a P) (hn : 0 < n) (hf : Flat P n) (u : R →ₗ[K] K) :
    F.T.Weight ((n : ℤ) • a) (tangent h hn hf u) := by
  apply weight_of_odd
  intro t
  apply Subtype.ext
  apply Dual.ext
  intro z
  have he := congrArg (fun p : G.Point R[X] => p.eval z) (h.scaling t)
  have hg : P.eval ((conjugate (F.T.τ t.val)⁻¹).pull z) =
      (P.eval z).comp (C (algebraMap K R (character a t.val : K)) * X) := by
    rw [← Hom.point_eval,conjugate_point,base_inv,inv_inv]
    exact he
  rw [localAd,Hom.tangent_apply,tangent_apply,hg,comp_C_mul_X_coeff,← map_pow,mul_comm,
    ← Algebra.smul_def,map_smul,character_smul,zpow_natCast,Units.val_pow_eq_pow_val]
  rfl

theorem higher_zero (h : Scaled F a P) (hs : d.RootSupport) (hr : d.NoDouble)
    (ha : a ∈ d.signedRoots) (hn : 2 ≤ n) (hf : Flat P n) (z : A) :
    (P.eval z).coeff n = 0 := by
  apply Representation.dual_ext (K := K)
  intro u
  have hn' : 0 < n := by omega
  have hw := tangent_weight h hn' hf u
  have hz : tangent h hn' hf u = 0 := by
    rcases (d.mem_signedRoots _).mp ha with h₁|h₂
    · exact hs.multiple hr h₁ _ hn _ hw
    obtain ⟨g,hg⟩ := d.reflection_normalizes _ h₂
    have hh := Flag.Implements.adjoint hg hw
    have hneg : d.rootReflection (-a) a = -a := by
      have hu := d.reflection_neg _ h₂
      rw [map_neg,neg_neg] at hu
      rw [← neg_neg (d.rootReflection (-a) a),hu]
    rw [map_smul,hneg] at hh
    apply (localAdEquiv g).map_eq_zero_iff.mp
    exact hs.multiple hr h₂ _ hn _ hh
  rw [← tangent_apply h hn' hf,hz,map_zero]
  rfl

theorem Scaled.unique (h : Scaled F a P) (k : Scaled F a Q)
    (hs : d.RootSupport) (hr : d.NoDouble) (ha : a ∈ d.signedRoots)
    (he : ∀ z, (P.eval z).coeff 1 = (Q.eval z).coeff 1) : P = Q := by
  have hw := h.mul k.inverse
  have hf : ∀ n, 2 ≤ n → Flat (P*Q⁻¹) n := by
    refine Nat.le_induction ?_ ?_
    · intro z i hi hi'
      have : i = 1 := by omega
      rw [this,h.first_product k.inverse,he,← k.first_product k.inverse,mul_inv_cancel,Point.one_eval,
        Polynomial.algebraMap_apply,coeff_C,ite_eq_right one_ne_zero]
    intro n hn ih z i hi hi'
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt|rfl
    · exact ih z i hi hlt
    · exact higher_zero hw hs hr ha hn ih z
  apply mul_inv_eq_one.mp
  apply Point.ext
  apply AlgHom.ext
  intro z
  rw [Point.one_eval,Polynomial.algebraMap_apply]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  change ((P*Q⁻¹).eval z).coeff i = (C _).coeff i
  rw [coeff_C]
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl,hw.zero]
  · rw [ite_eq_right hi]
    exact hf (i+2) (by omega) z i (by omega) (by omega)
end
end CharTwo.Geometric
