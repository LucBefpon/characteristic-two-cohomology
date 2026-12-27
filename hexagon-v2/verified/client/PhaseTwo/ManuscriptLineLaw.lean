import PhaseTwo.ManuscriptLinePic

/-!
# The group law on isomorphism classes is tensor product
-/
namespace PhaseTwo.ManuscriptPicard.Lines
noncomputable section
open Grading
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

variable {R M N P L : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Field L] [Algebra R L] [IsFractionRing R L]
    {I J U : Submodule R L}

variable [IsDomain R]

theorem mk_ideal (I : FractionUnits R) :
    picClass R (mk (invertible I)) = classMap I :=
  value _ (I := I) (LinearEquiv.refl _ _)

theorem tensor_line (h : Line R M) (k : Line R N) : Line R (M ⊗[R] N) := by
  obtain ⟨I,⟨e⟩⟩ := line_iff.mp h
  obtain ⟨J,⟨f⟩⟩ := line_iff.mp k
  exact line_iff.mpr ⟨I*J,⟨(TensorProduct.congr e f).trans (tensor I J)⟩⟩

theorem mk_tensor (h : Line R M) (k : Line R N) :
    mk (tensor_line h k) = mk h * mk k := by
  obtain ⟨I,⟨e⟩⟩ := line_iff.mp h
  obtain ⟨J,⟨f⟩⟩ := line_iff.mp k
  apply (picClass R).injective
  rw [map_mul]
  change toClass (mk (tensor_line h k)) = toClass (mk h) * toClass (mk k)
  rw [value h e,value k f,← map_mul]
  exact value _ (I := I*J) ((TensorProduct.congr e f).trans (tensor I J))

omit [IsDomain R] in
theorem regular (R : Type) [CommRing R] : Line R R :=
  ⟨R,inferInstance,inferInstance,⟨TensorProduct.lid R R⟩⟩

theorem mk_one (R : Type) [CommRing R] [IsDomain R] : mk (regular R) = 1 := by
  apply (picClass R).injective
  rw [map_one]
  exact (value (regular R) (I := 1) one).trans (map_one _)

theorem mk_inverse (h : Line R M) (k : Line R N) (e : (M ⊗[R] N) ≃ₗ[R] R) :
    (mk h)⁻¹ = mk k := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mk_tensor,← mk_one R]
  exact (eq_iff _ _).mpr ⟨e⟩

end
end PhaseTwo.ManuscriptPicard.Lines
