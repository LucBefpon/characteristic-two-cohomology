import PhaseTwo.Average

/-!
# The quadratic error of coefficient retraction

The retraction need only fix 1. On two arguments defined over the
original field its covariance is the retraction of the product of the
two errors. This is the point allowing descent without a Galois or
separability assumption.
-/

namespace PhaseTwo
open CharTwo
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

section Bilinear

variable {L R : Type} [Field L] [CommRing R] [Algebra L R]

def leibnizError (f : R →ₗ[L] R) (x : R) : R →ₗ[L] R where
  toFun y := f (x * y) - (f x * y + x * f y)
  map_add' a b := by
    rw [mul_add, map_add, map_add, mul_add, mul_add]
    abel
  map_smul' c y := by
    rw [RingHom.id_apply, mul_smul_comm, map_smul, map_smul, mul_smul_comm, mul_smul_comm,
      smul_sub, smul_add]

theorem leibnizError_comm (f : R →ₗ[L] R) (x y : R) :
    leibnizError f x y = leibnizError f y x := by
  change f (x * y) - (f x * y + x * f y) = f (y * x) - (f y * x + y * f x)
  rw [mul_comm x y, mul_comm (f x), mul_comm x, add_comm]

theorem error_span (f : R →ₗ[L] R) {X Y : Set R} (Z : Submodule L R)
    (h : ∀ x ∈ X, ∀ y ∈ Y, leibnizError f x y ∈ Z)
    {x y : R} (hx : x ∈ Submodule.span L X) (hy : y ∈ Submodule.span L Y) :
    leibnizError f x y ∈ Z := by
  rw [leibnizError_comm]
  suffices Submodule.span L X ≤ Z.comap (leibnizError f y) from this hx
  apply Submodule.span_le.mpr
  intro a ha
  rw [SetLike.mem_coe, Submodule.mem_comap, leibnizError_comm]
  suffices Submodule.span L Y ≤ Z.comap (leibnizError f a) from this hy
  exact Submodule.span_le.mpr (h a ha)

end Bilinear

section Retraction

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A B C D : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
  [CommRing C] [Algebra K C] [CommRing D] [Algebra L D]
  {i : A →+* B} {j : C →+* D} (hi : Scalar.Extends K L i) (hj : Scalar.Extends K L j)
  (u : L →ₗ[K] K) (hu : u 1 = 1) (φ : B ≃ₐ[L] D)

/-- Measure the error on the source by using the given splitting. -/
def difference : B →ₗ[L] B :=
  LinearMap.id - φ.symm.toLinearMap.comp (average hi hj u φ)

theorem difference_apply (x : B) :
    φ (difference hi hj u φ x) = φ x - average hi hj u φ x := by
  change φ (x - φ.symm (average hi hj u φ x)) = _
  rw [map_sub, AlgEquiv.apply_symm_apply]

theorem difference_base (x : A) :
    φ (difference hi hj u φ (i x)) = φ (i x) - j (hj.part u (φ (i x))) := by
  rw [difference_apply, average_base]

include hu in
theorem difference_mem {I : Ideal C} (x : A) (a : C)
    (hx : φ (i x) - j a ∈ I.map j) :
    φ (difference hi hj u φ (i x)) ∈ I.map j := by
  have ha : j (hj.part u (φ (i x) - j a)) ∈ I.map j :=
    Ideal.mem_map_of_mem _ (hj.part_mem u hx)
  rw [map_sub, hj.part_apply, hu, one_smul, map_sub] at ha
  rw [difference_base, ← sub_sub_sub_cancel_right _ _ (j a)]
  exact (I.map j).sub_mem hx ha

include hu in
theorem error_formula (x y : A) :
    let f := difference hi hj u φ
    let z := φ (f (i x)) * φ (f (i y))
    φ (leibnizError f (i x) (i y)) = -(z + j (hj.part u z)) := by
  let f := difference hi hj u φ
  change φ (f (i x * i y) - (f (i x) * i y + i x * f (i y))) =
    -(φ (f (i x)) * φ (f (i y)) + j (hj.part u (φ (f (i x)) * φ (f (i y)))))
  unfold f
  rw [map_sub, map_add, map_mul φ, map_mul φ, ← map_mul i, difference_base,
    difference_base, difference_base, retract_difference hj u hu, map_mul i, map_mul φ,
    map_sub j, map_mul j]
  ring

include hu in
theorem error_mem {I : Ideal C} (x y : A)
    (hz : φ (difference hi hj u φ (i x)) * φ (difference hi hj u φ (i y)) ∈ I.map j) :
    φ (leibnizError (difference hi hj u φ) (i x) (i y)) ∈ I.map j := by
  rw [error_formula hi hj u hu]
  exact (I.map j).neg_mem ((I.map j).add_mem hz (Ideal.mem_map_of_mem _ (hj.part_mem u hz)))

theorem image_of_difference_zero (h : ∀ z, difference hi hj u φ z = 0) (x : A) :
    ∃ y, j y = φ (i x) := by
  have he := difference_base hi hj u φ x
  rw [h, map_zero] at he
  exact ⟨_, (sub_eq_zero.mp he.symm).symm⟩

end Retraction

end
end PhaseTwo
