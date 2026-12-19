import CharTwo.SymbolJet
import CharTwo.Adjoint

/-!
# Convolution of length-three jets

Extracting the first three coefficients of a jet gives three
distributions. Convolution of jets induces the ordinary Cauchy
product of the distributions, in their given order.
-/

namespace CharTwo.Local.Jet
noncomputable section
open Polynomial Symbol.Jets AffineGroup
open scoped TensorProduct
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

abbrev CoeffRing (K : Type) [Field K] := Trunc K 3

def representative : CoeffRing K →ₗ[K] K[X] :=
  ((cut K (B := K) 3).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cut_surjective (K := K) 3))).choose

theorem cut_repr (u : CoeffRing K) : cut K 3 (representative u) = u :=
  LinearMap.congr_fun ((cut K (B := K) 3).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cut_surjective (K := K) 3))).choose_spec u

def component (i : Fin 3) : CoeffRing K →ₗ[K] K := (lcoeff K (i : ℕ)).comp representative

theorem component_cut (p : K[X]) (i : Fin 3) : component i (cut K 3 p) = p.coeff i :=
  coeff_eq (cut_repr _) i.isLt

theorem component_scalar (a : K) (i : Fin 3) :
    component i (algebraMap K (CoeffRing K) a) = if (i : ℕ) = 0 then a else 0 := by
  change component i (cut K 3 (C a)) = _
  rw [component_cut, coeff_C]

theorem component_mul_zero (u v : CoeffRing K) :
    component 0 (u*v) = component 0 u * component 0 v := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) _ u
  obtain ⟨q, rfl⟩ := cut_surjective (K := K) _ v
  simp only [← map_mul, component_cut, Fin.val_zero, coeff_mul,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

theorem component_mul_one (u v : CoeffRing K) :
    component 1 (u*v) = component 0 u * component 1 v + component 1 u * component 0 v := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) _ u
  obtain ⟨q, rfl⟩ := cut_surjective (K := K) _ v
  rw [← map_mul, component_cut, component_cut, component_cut, component_cut, component_cut]
  change (p*q).coeff (0+1) = _
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  rfl

theorem component_mul_two (u v : CoeffRing K) :
    component 2 (u*v) = component 0 u * component 2 v +
      (component 1 u * component 1 v + component 2 u * component 0 v) := by
  obtain ⟨p, rfl⟩ := cut_surjective (K := K) _ u
  obtain ⟨q, rfl⟩ := cut_surjective (K := K) _ v
  rw [← map_mul]
  simp only [component_cut]
  change (p*q).coeff (0+1+1) = _
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rfl

variable (G : AffineGroup K A)

def term (i : Fin 3) (u : A →ₗ[K] CoeffRing K) : G.Dual :=
  Dual.ofLin G ((component i).comp u)

theorem term_apply (i : Fin 3) (u : A →ₗ[K] CoeffRing K) (a : A) :
    (term G i u).lin a = component i (u a) := rfl

theorem term_zero (i : Fin 3) : term G i 0 = 0 := by
  ext a
  rw [term_apply, LinearMap.zero_apply, map_zero]
  rfl

variable (u v : A →ₗ[K] CoeffRing K)

theorem conv_const :
    term G 0 (G.conv u v) = term G 0 u * term G 0 v := by
  ext a
  rw [term_apply, Dual.mul_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => rw [map_add, map_add, ht, hs, map_add]
  | tmul a b => rw [pair_tmul, pair_tmul, term_apply, term_apply, component_mul_zero]

theorem conv_first :
    term G 1 (G.conv u v) = term G 0 u * term G 1 v + term G 1 u * term G 0 v := by
  ext a
  rw [term_apply, Dual.lin_add, LinearMap.add_apply, Dual.mul_apply, Dual.mul_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs, add_add_add_comm]
  | tmul a b => simp only [pair_tmul, term_apply, component_mul_one]

theorem conv_second :
    term G 2 (G.conv u v) = term G 0 u * term G 2 v +
      (term G 1 u * term G 1 v + term G 2 u * term G 0 v) := by
  ext a
  simp only [term_apply, Dual.lin_add, LinearMap.add_apply, Dual.mul_apply, conv_apply]
  generalize G.Δ a = t
  induction t using TensorProduct.inductionOn with
  | add t s ht hs =>
    simp only [map_add, ht, hs]
    abel
  | tmul a b => simp only [pair_tmul, term_apply, component_mul_two]

end
end CharTwo.Local.Jet
