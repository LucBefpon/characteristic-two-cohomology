import PhaseTwo.ManuscriptVolumeAtlas

/-!
# A determinant of derivations is an alternating multiderivation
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
variable {A R : Type} [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]
    [Fintype ι] {u : R →ₐ[K] A} {D : ι → R →ₗ[K] A} {J : (ι → R) → R}

def gradient (D : ι → R →ₗ[K] A) (s : ι → R) : Matrix ι ι A :=
  Matrix.of fun i j => D j (s i)

omit [Fintype ι] in
theorem gradient_update (D : ι → R →ₗ[K] A) (s : ι → R) (i : ι) (a : R) :
    gradient D (Function.update s i a) =
      (gradient D s).updateRow i (fun j => D j a) := by
  ext l j
  by_cases he : l = i
  · subst l
    simp [gradient]
  simp [gradient,he]

theorem jacobian_of_det {B : Type} [CommRing B] [Algebra B R] (hi : Function.Injective u)
    (h : ∀ s, u (J s) = (gradient D s).det)
    (hd : ∀ j x y, D j (x*y) = u x * D j y + u y * D j x)
    (hb : ∀ j (b : B), D j (algebraMap B R b) = 0) :
    Jacobian B J ∧ AffineIn K J := by
  have hadd (s i a b) : J (Function.update s i (a+b)) =
      J (Function.update s i a) + J (Function.update s i b) := by
    apply hi
    rw [map_add,h,h,h,gradient_update,gradient_update,gradient_update,
      ←Matrix.det_updateRow_add]
    simp only [map_add,Pi.add_def]
  refine ⟨⟨hadd,?_,?_,?_⟩,?_⟩
  · intro s i a b
    apply hi
    rw [map_add,map_mul,map_mul,h,h,h,gradient_update,gradient_update,gradient_update,
      ←Matrix.det_updateRow_smul,←Matrix.det_updateRow_smul,←Matrix.det_updateRow_add]
    simp only [hd,Pi.add_def,Pi.smul_def,smul_eq_mul]
  · intro s i b
    apply hi
    rw [map_zero,h]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [gradient,hb]
  · intro s i j hne
    apply hi
    rw [map_zero,h,gradient_update]
    exact Matrix.det_updateRow_eq_zero (M := gradient D s) (Ne.symm hne)
  intro s i a b c
  rw [hadd]
  congr 1
  apply hi
  rw [map_smul,h,h,gradient_update,gradient_update,Algebra.smul_def c ((gradient D s).updateRow i (fun j => D j b)).det,
    ← Matrix.det_updateRow_smul]
  have he : (fun j => D j (c • b)) = algebraMap K A c • (fun j => D j b) := by
    funext j
    rw [map_smul,Algebra.smul_def];rfl
  rw [he]

end
end PhaseTwo.ManuscriptVolume
