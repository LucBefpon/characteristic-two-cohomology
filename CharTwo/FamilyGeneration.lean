import CharTwo.FamilyExtended
import Mathlib.RingTheory.FiniteType

/-!
# Generators of the extended adic Rees algebra

One needs the constants, the parameter and x t⁻¹ for a generating
set of the ideal. Ideal multiplication handles all positive orders.
-/
namespace CharTwo.Family
noncomputable section
open Symbol
set_option autoImplicit false
set_option maxHeartbeats 650000

variable (K : Type) {R : Type} [Field K] [CommRing R] [Algebra K R]
  (W : ℕ → Ideal R) [Filtration W]

open AddMonoidAlgebra

def constant : R →ₐ[K] Rees K W where
  toFun x := mon K W 0 x (mem_zero W _)
  map_one' := mon_one K W
  map_zero' := mon_zero K W _ _
  map_add' _ _ := mon_add K W _ _
  map_mul' _ _ := (mon_mul K W (i := 0) (j := 0) _ _ _).symm
  commutes' := mon_scalar K W

theorem constant_val (x : R) : (constant K W x).val = single 0 x := rfl

variable {K W}

def row (L : Subalgebra K (AddMonoidAlgebra R ℤ))
    (c : ∀ x, single 0 x ∈ L) (n : ℕ) : Ideal R where
  carrier := {x | single (-(n : ℤ)) x ∈ L}
  zero_mem' := by simp only [Set.mem_ofPred_eq,single_zero,L.zero_mem]
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq,single_add]
    exact L.add_mem hx hy
  smul_mem' a x hx := by
    have h := L.mul_mem (c a) hx
    rw [single_mul_single,zero_add] at h
    exact h

theorem row_mul (L : Subalgebra K (AddMonoidAlgebra R ℤ))
    (c : ∀ x, single 0 x ∈ L) (n m : ℕ) :
    row L c n * row L c m ≤ row L c (n+m) := by
  apply Ideal.mul_le.mpr
  intro x hx y hy
  have h := L.mul_mem (show single (-(n : ℤ)) x ∈ L from hx)
    (show single (-(m : ℤ)) y ∈ L from hy)
  rw [single_mul_single,← neg_add,← Int.natCast_add] at h
  exact h

theorem row_powers (L : Subalgebra K (AddMonoidAlgebra R ℤ))
    (c : ∀ x, single 0 x ∈ L) (m : Ideal R) (h : m ≤ row L c 1) (n : ℕ) :
    m ^ n ≤ row L c n := by
  induction n with
  | zero => exact fun x _ => c x
  | succ i hi =>
    rw [pow_succ]
    exact (mul_le_mul' hi h).trans (row_mul L c i 1)

theorem positive_monomials (L : Subalgebra K (AddMonoidAlgebra R ℤ))
    (c : ∀ x, single 0 x ∈ L) (ht : single 1 1 ∈ L) (n : ℕ) (x : R) :
    single (n : ℤ) x ∈ L := by
  induction n with
  | zero => exact c x
  | succ n hn =>
    have he := L.mul_mem hn ht
    rwa [single_mul_single,mul_one,← Int.natCast_succ] at he

theorem generated (m : Ideal R) (L : Subalgebra K (Rees K (adic m)))
    (hc : ∀ x, constant K (adic m) x ∈ L) (ht : t K (adic m) ∈ L)
    (hs : ∀ x ∈ m, single (-1) x ∈ L.map (Rees K (adic m)).val) : L = ⊤ := by
  let U := L.map (Rees K (adic m)).val
  have c : ∀ x, single 0 x ∈ U := fun x => ⟨_,hc x,rfl⟩
  have he : m ≤ row U c 1 := fun x hx => hs x hx
  apply top_unique
  intro a ha
  clear ha
  induction a using Family.induction K (adic m) with
  | zero => exact L.zero_mem
  | add x y hx hy => exact L.add_mem hx hy
  | term j x hx =>
    have hm : single j x ∈ U := by
      rcases le_total 0 j with hj|hj
      · have r := positive_monomials U c ⟨_,ht,rfl⟩ j.toNat x
        rwa [Int.toNat_of_nonneg hj] at r
      · have r : single (-((-j).toNat : ℤ)) x ∈ U := row_powers U c m he _ hx
        rwa [Int.toNat_of_nonneg (neg_nonneg.mpr hj),neg_neg] at r
    obtain ⟨b,hb,hb'⟩ := hm
    have eq : b = mon K (adic m) j x hx := Subtype.ext hb'
    exact eq ▸ hb

end
end CharTwo.Family
