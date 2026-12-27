import CharTwo.BarNerveComparison

/-! Degree projections and finite reconstruction in intrinsic function coordinates. -/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

namespace Regular

def project (G : AffineGroup K A) (n : ℕ) : Regular G →ₗ[K] Power K A n :=
  (coefficient G n).comp (functions G).symm.toLinearMap

@[simp] theorem project_eq (f : Regular G) (n : ℕ) : project G n f = f.coeff n := by
  obtain ⟨g,rfl⟩ := (functions G).surjective f
  change coefficient G n ((functions G).symm (functions G g)) = _
  rw [AlgEquiv.symm_apply_apply, functions_coeff]

def incl (G : AffineGroup K A) (n : ℕ) : Power K A n →ₗ[K] Regular G :=
  (functions G).toLinearMap.comp
    ((piece K G.Dual n).subtype.comp (degreeFunctions G n).symm.toLinearMap)

@[simp] theorem incl_same (n : ℕ) (a : Power K A n) :
    (incl G n a).coeff n = a := (degreeFunctions G n).apply_symm_apply a

theorem incl_other {n m : ℕ} (a : Power K A n) (h : m ≠ n) : (incl G n a).coeff m = 0 :=
  coefficient_other ((degreeFunctions G n).symm a).prop h

theorem coeff_zero (n : ℕ) : (0 : Regular G).coeff n = 0 :=
  (project_eq (0 : Regular G) _).symm.trans (map_zero _)

theorem coeff_add (f g : Regular G) (n : ℕ) :
    (f+g).coeff n = f.coeff n + g.coeff n := by
  rw [← project_eq, map_add, project_eq, project_eq]

theorem coeff_smul (c : K) (f : Regular G) (n : ℕ) :
    (c • f).coeff n = c • f.coeff n := by rw [← project_eq, map_smul, project_eq]

theorem sum_incl (f : Regular G) {N : ℕ} (hN : ∀ n, N < n → f.coeff n = 0) :
    ∑ n ∈ Finset.range (N+1), incl G n (f.coeff n) = f := by
  apply Regular.ext
  funext m
  rw [← project_eq, map_sum]
  simp only [project_eq]
  by_cases hm : m ≤ N
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      (fun n _ hn => incl_other _ (Ne.symm hn)), incl_same]
  · rw [hN _ (Nat.lt_of_not_ge hm)]
    exact Finset.sum_eq_zero fun n hn => incl_other _ (by
      have := Finset.mem_range.mp hn
      omega)

end Regular

end
end CharTwo.Bar.Nerve
