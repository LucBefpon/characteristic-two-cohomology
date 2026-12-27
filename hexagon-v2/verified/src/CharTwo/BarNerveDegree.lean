import CharTwo.BarNerveComponents
import CharTwo.BarNerveRestriction

/-!
# Inhomogeneous differential and cup on individual coordinate rings
These are operations on the powers themselves. The value on a tuple
with the specified length determines the operation uniquely.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

namespace Degree
open Regular
variable {n m : ℕ}

theorem incl_injective (G : AffineGroup K A) (n : ℕ) :
    Function.Injective (incl G n) := by
  intro x y h
  simpa only [incl_same] using congrArg (fun z => z.coeff n) h

theorem incl_degree (a : Power K A n) : (incl G n a).Homogeneous n :=
  fun _ h => incl_other _ h

theorem incl_coeff {f : Regular G} (hf : f.Homogeneous n) : incl G n (f.coeff n) = f := by
  apply Regular.ext
  funext m
  by_cases h : m = n
  · subst m
    rw [incl_same]
  · rw [incl_other _ h,hf m h]

theorem eval_incl (a : Power K A n) (l : List (G.Point R)) (h : l.length = n) :
    (incl G n a).eval l = atTuple l h a := by rw [eval_tuple _ _ h, incl_same]

theorem homogeneous_mul {f g : Regular G} (hf : f.Homogeneous n) (hg : g.Homogeneous m) :
    (f*g).Homogeneous (n+m) := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  obtain ⟨g,rfl⟩ := (functions G).surjective g
  rw [← map_mul, functions_homogeneous]
  exact mul_mem_piece ((functions_homogeneous _ _).mp hf) ((functions_homogeneous _ _).mp hg)

def coboundary (G : AffineGroup K A) (n : ℕ) : Power K A n →ₗ[K] Power K A (n+1) :=
  (project G (n+1)).comp ((Regular.d G).comp (incl G n))

theorem incl_coboundary (a : Power K A n) :
    incl G (n+1) (coboundary G n a) = Regular.d G (incl G n a) := by
  rw [coboundary, LinearMap.comp_apply, LinearMap.comp_apply, project_eq]
  exact incl_coeff (d_homogeneous (incl_degree a))

theorem eval_coboundary (a : Power K A n) (l : List (G.Point R)) (h : l.length = n+1) :
    atTuple l h (coboundary G n a) = faces (incl G n a).eval l := by
  rw [← eval_incl, incl_coboundary, eval_d]

theorem unique_coboundary (a : Power K A n) (b : Power K A (n+1))
    (hb : ∀ {R : Type} [CommRing R] [Algebra K R] (l : List (G.Point R)) (h : l.length = n+1),
      atTuple l h b = faces (incl G n a).eval l) : b = coboundary G n a := by
  let u := AlgHom.id K (Power K A (n+1))
  have e := (hb (tuple G (n+1) u) (tuple_length _ _)).trans
    (eval_coboundary a _ (tuple_length _ u)).symm
  rw [atTuple_tuple] at e
  exact e

theorem coeff_d_zero (f : Regular G) : (Regular.d G f).coeff 0 = 0 := by
  obtain ⟨f,rfl⟩ := (functions G).surjective f
  rw [Regular.d, differential_e, functions_coeff, coefficient_zero, delta_nil]
  rfl

theorem coeff_d (f : Regular G) (n : ℕ) : (Regular.d G f).coeff (n+1) = coboundary G n (f.coeff n) := by
  obtain ⟨N,hN⟩ := f.finite
  rw [← sum_incl f hN, map_sum, ← project_eq, map_sum, ← project_eq _ n, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [project_eq, project_eq]
  by_cases hi : n = i
  · subst i
    rw [incl_same, ← incl_coboundary, incl_same]
  · rw [incl_other _ hi, map_zero]
    exact (d_homogeneous (incl_degree _)) _ (by omega)

/-- The first block has length n and the second has length m. -/
def blocks (G : AffineGroup K A) {n m : ℕ} (a : Power K A n) (b : Power K A m) :
    Power K A (n+m) := (incl G n a * incl G m b).coeff (n+m)

theorem incl_blocks (a : Power K A n) (b : Power K A m) :
    incl G (n+m) (blocks G a b) = incl G n a * incl G m b :=
  incl_coeff (homogeneous_mul (incl_degree a) (incl_degree b))

theorem eval_blocks (a : Power K A n) (b : Power K A m) (l r : List (G.Point R))
    (hl : l.length = n) (hr : r.length = m) :
    atTuple (l++r) (by simp [hl,hr]) (blocks G a b) = atTuple l hl a * atTuple r hr b := by
  rw [← eval_incl, incl_blocks, eval_cup_append (incl_degree a) _ _ _ hl,
    eval_incl _ _ hl, eval_incl _ _ hr]

variable [CharP K 2]

theorem coboundary_sq (a : Power K A n) : coboundary G (n+1) (coboundary G n a) = 0 := by
  apply incl_injective G (n+1+1)
  rw [incl_coboundary, incl_coboundary, Regular.d, differential_sq, map_zero]

theorem coboundary_zero (a : Power K A 0) : coboundary G 0 a = 0 := by
  apply incl_injective G 1
  rw [incl_coboundary, map_zero]
  obtain ⟨f,hf⟩ := (functions G).surjective (incl G 0 a)
  have h : f ∈ piece K G.Dual 0 :=
    (functions_homogeneous _ _).mp (hf.symm ▸ incl_degree a)
  rw [← hf, Regular.d, differential_e, of_mem_piece_zero h, delta_scalar, map_zero]

end Degree

end
end CharTwo.Bar.Nerve
