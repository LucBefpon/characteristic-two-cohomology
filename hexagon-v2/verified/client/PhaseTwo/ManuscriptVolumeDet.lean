import PhaseTwo.ManuscriptVolumeMatrix

/-!
# Differentiating determinants in the coordinate algebra
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Jacobson Module
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 180000

variable {ι K E : Type} [Field K] [Field E] [Algebra K E]
    {s t : ι → E} {d e : ι → E →ₗ[K] E}

variable {A : Type} [CommRing A] {D : A →+ A}

theorem product (hd : Leibniz D) (I : Finset ι) (x : ι → A) :
    D (∏ i ∈ I, x i) = ∑ i ∈ I, D (x i) * ∏ j ∈ I.erase i, x j := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty,hd.one,Finset.sum_empty]
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi,hd,ih,Finset.sum_insert hi,Finset.erase_insert hi,
      mul_comm _ (D _),add_comm,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : i ≠ j := by rintro rfl;exact hi hj
    rw [Finset.erase_insert_of_ne he,Finset.prod_insert (fun hm => hi (Finset.mem_of_mem_erase hm)),
      mul_left_comm]

variable [Fintype ι]

theorem columns (hd : Leibniz D) (M : Matrix ι ι A) :
    D M.det = ∑ j, (M.updateCol j (fun i => D (M i j))).det := by
  simp only [Matrix.det_apply,Units.smul_def,map_sum,map_zsmul,product hd,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [←Finset.mul_prod_erase Finset.univ
    (fun i => M.updateCol j (fun a => D (M a j)) (σ i) i) (Finset.mem_univ j)]
  congr 2
  · simp
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (Finset.mem_erase.mp hi).1]

theorem det_deriv (hd : Leibniz D) (M N : Matrix ι ι A)
    (h : ∀ i j, D (M i j) = (M*N) i j) :
    D M.det = N.trace * M.det := by
  rw [columns hd,Matrix.trace,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (fun i => D (M i j)) = (fun k => ∑ i, N i j • M k i) := by
    funext i
    rw [h,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he,Matrix.det_updateCol_sum];rfl

end
end PhaseTwo.ManuscriptVolume
