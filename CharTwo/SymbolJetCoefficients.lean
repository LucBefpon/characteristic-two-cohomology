import CharTwo.SymbolSubgroupLift

/-!
# Coefficients of finite jets

The operations of reading and writing coefficients are relative to
the base field. In particular the top coefficient can subsequently
be projected from an extension back to the original field.
-/
namespace CharTwo.Symbol.Jets
open Polynomial
noncomputable section
set_option autoImplicit false

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n i : ℕ}

def representative (K : Type) [Field K] [Algebra K L] (n : ℕ) (x : Trunc L n) : L[X] :=
  (cut_surjective (K := K) n x).choose

theorem represents (x : Trunc L n) : cut K n (representative K n x) = x :=
  (cut_surjective (K := K) n x).choose_spec

def read (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] (n i : ℕ) :
    Trunc L n →ₗ[K] L where
  toFun x := if i < n then (representative K n x).coeff i else 0
  map_add' x y := by
    by_cases hi : i < n
    · simp only [ite_eq_left hi]
      rw [← coeff_add]
      exact coeff_eq (K := K) (by rw [represents,map_add,represents,represents]) hi
    · simp only [ite_eq_right hi,add_zero]
  map_smul' c x := by
    by_cases hi : i < n
    · simp only [ite_eq_left hi,RingHom.id_apply]
      rw [← AddMonoidAlgebra.coeff_smul_apply]
      exact coeff_eq (K := K) (by rw [represents,map_smul,represents]) hi
    · simp only [ite_eq_right hi,smul_zero]

theorem read_cut (hi : i < n) (p : L[X]) :
    read K L n i (cut K n p) = p.coeff i :=
  (ite_eq_left hi).trans (coeff_eq (represents _) hi)

theorem read_truncate (hi : i < n) (x : Trunc L (n+1)) :
    read K L n i (truncate K n x) = read K L (n+1) i x := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) _ x
  rw [truncate_cut,read_cut hi,read_cut (by omega : i < n+1)]

theorem read_origin (hn : 0 < n) (x : Trunc L n) :
    read K L n 0 x = origin K L hn x := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) _ x
  rw [origin_cut,read_cut hn]

theorem read_one (hi : i < n) :
    read K L n i 1 = if i = 0 then 1 else 0 := by
  rw [← map_one (cut K (B := L) n),read_cut hi,coeff_one]

theorem read_mul (hi : i < n) (x y : Trunc L n) :
    read K L n i (x*y) = ∑ u ∈ Finset.antidiagonal i, read K L n u.1 x * read K L n u.2 y := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) _ x
  obtain ⟨q,rfl⟩ := cut_surjective (K := K) _ y
  rw [← map_mul,read_cut hi,coeff_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := Finset.mem_antidiagonal.mp hu
  rw [read_cut (by omega : u.1 < n),read_cut (by omega : u.2 < n)]

theorem read_ext {x y : Trunc L n} (h : ∀ i, i < n → read K L n i x = read K L n i y) :
    x = y := by
  obtain ⟨p,rfl⟩ := cut_surjective (K := K) _ x
  obtain ⟨q,rfl⟩ := cut_surjective (K := K) _ y
  apply cut_eq_iff.mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  have he := h i hi
  rw [read_cut hi,read_cut hi] at he
  rw [coeff_sub,he,sub_self]

def write (K : Type) [Field K] [Algebra K L] (n : ℕ) (a : ℕ → L) : Trunc L n :=
  cut K n (∑ j ∈ Finset.range n, monomial j (a j))

theorem read_write (hi : i < n) (a : ℕ → L) : read K L n i (write K n a) = a i := by
  rw [write,read_cut hi,finsetSum_coeff,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · rw [coeff_monomial,Finsupp.single_eq_same]
  intro j _ hj
  rw [coeff_monomial,Finsupp.single_eq_of_ne hj.symm]

end
end CharTwo.Symbol.Jets
