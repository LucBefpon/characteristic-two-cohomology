import PhaseTwo.IsotypicColumns

/-! # Inclusions and projections in a split isotypic family -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)] {n : I → ℕ}
namespace Rows
variable (r : Rows W I U n)

def read (i : I) (k : Fin (n i)) : N →ₗ[E] U i :=
  (LinearMap.proj k).comp ((LinearMap.proj i).comp r.e.toLinearMap)

def put (i : I) (k : Fin (n i)) : U i →ₗ[E] N :=
  r.e.symm.toLinearMap.comp ((LinearMap.single E (fun j => Fin (n j) → U j) i).comp
    (LinearMap.single E (fun _ : Fin (n i) => U i) k))

theorem read_apply (i : I) (k : Fin (n i)) (x : N) : r.read i k x = r.e x i k := rfl

theorem put_apply (i : I) (k : Fin (n i)) (x : U i) :
    r.e (r.put i k x) = Pi.single i (Pi.single k x) :=
  r.e.apply_symm_apply _

theorem read_put (i : I) (k : Fin (n i)) (x : U i) : r.read i k (r.put i k x) = x := by
  rw [r.read_apply,r.put_apply,Pi.single_eq_same,Pi.single_eq_same]

theorem read_other {i j : I} (h : i ≠ j) (k : Fin (n i)) (l : Fin (n j)) (x : U j) :
    r.read i k (r.put j l x) = 0 := by
  rw [r.read_apply,r.put_apply,Pi.single_eq_of_ne h]
  rfl

theorem read_ne {i : I} {k l : Fin (n i)} (h : k ≠ l) (x : U i) :
    r.read i k (r.put i l x) = 0 := by
  rw [r.read_apply,r.put_apply,Pi.single_eq_same,Pi.single_eq_of_ne h]

theorem ext {x y : N} (h : ∀ i k, r.read i k x = r.read i k y) : x = y :=
  r.e.injective (funext fun i => funext (h i))

theorem read_action (i : I) (k : Fin (n i)) (u : J.Dual) (x : N) :
    r.read i k (W.action u x) = (r.act i).action u (r.read i k x) :=
  r.equivariant u x i k

theorem put_action (i : I) (k : Fin (n i)) (u : J.Dual) (x : U i) :
    W.action u (r.put i k x) = r.put i k ((r.act i).action u x) := by
  apply r.ext
  intro j l
  rw [r.read_action]
  by_cases hj : j = i
  · subst j
    by_cases hl : l = k
    · subst l
      rw [r.read_put,r.read_put]
    rw [r.read_ne hl,r.read_ne hl,map_zero]
  rw [r.read_other hj,r.read_other hj,map_zero]

def row (i : I) : Module.End E N :=
  r.e.symm.toLinearMap.comp ((LinearMap.single E (fun j => Fin (n j) → U j) i).comp
    ((LinearMap.proj i).comp r.e.toLinearMap))

theorem row_apply (i : I) (x : N) : r.e (r.row i x) = Pi.single i (r.e x i) :=
  r.e.apply_symm_apply _

theorem read_row (i : I) (k : Fin (n i)) (x : N) : r.read i k (r.row i x) = r.read i k x := by
  rw [r.read_apply,r.row_apply,Pi.single_eq_same]
  rfl

theorem read_away {i j : I} (h : i ≠ j) (k : Fin (n i)) (x : N) : r.read i k (r.row j x) = 0 := by
  rw [r.read_apply,r.row_apply,Pi.single_eq_of_ne h]
  rfl

theorem row_sum (i : I) (x : N) :
    ∑ k : Fin (n i), r.put i k (r.read i k x) = r.row i x := by
  apply r.ext
  intro j l
  rw [map_sum]
  by_cases hj : j = i
  · subst j
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _),r.read_put,r.read_row]
    exact fun k _ h => r.read_ne h.symm _
  rw [r.read_away hj]
  exact Finset.sum_eq_zero fun _ _ => r.read_other hj _ _ _

theorem total [Fintype I] (x : N) : ∑ i, r.row i x = x := by
  apply r.ext
  intro j l
  rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),r.read_row]
  exact fun _ _ h => r.read_away h.symm _ _

end Rows
end
end PhaseTwo.Isotypic
