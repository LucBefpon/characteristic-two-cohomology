import PhaseTwo.CoverTwistDef

/-! # Semilinear maps and the scalar twist of a test algebra -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B C D R S : Type}
    [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]
    [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
    {σ : L ≃ₐ[K] L}


def Semi (σ : L ≃ₐ[K] L) (u : B ≃+* C) : Prop :=
  ∀ c : L, u (algebraMap L B c) = algebraMap L C (σ c)

namespace Semi
variable {u : B ≃+* C} {v : R ≃+* S}

theorem symm (h : Semi σ u) : Semi σ.symm u.symm := by
  intro c
  apply u.injective
  rw [h,RingEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

def map (hu : Semi σ u) (hv : Semi σ v) (p : B →ₐ[L] R) : C →ₐ[L] S where
  __ := v.toRingHom.comp (p.toRingHom.comp u.symm.toRingHom)
  commutes' c := by
    change v (p (u.symm (algebraMap L C c))) = _
    rw [hu.symm,p.commutes,hv,AlgEquiv.apply_symm_apply]

theorem map_apply (hu : Semi σ u) (hv : Semi σ v) (p : B →ₐ[L] R) (b : B) :
    hu.map hv p (u b) = v (p b) := by
  change v (p (u.symm (u b))) = _
  rw [RingEquiv.symm_apply_apply]

theorem inverse_map (hu : Semi σ u) (hv : Semi σ v) (p : B →ₐ[L] R) :
    hu.symm.map hv.symm (hu.map hv p) = p := by
  apply AlgHom.ext
  intro b
  change v.symm (hu.map hv p (u b)) = _
  rw [hu.map_apply hv,RingEquiv.symm_apply_apply]

theorem map_inverse (hu : Semi σ u) (hv : Semi σ v) (p : C →ₐ[L] S) :
    hu.map hv (hu.symm.map hv.symm p) = p :=
  hu.symm.inverse_map hv.symm p

end Semi

/-- Same ring, with the scalar map precomposed by σ. -/
def Turn (_σ : L ≃ₐ[K] L) (R : Type) := R
namespace Turn

instance ring (σ : L ≃ₐ[K] L) (R : Type) [CommRing R] : CommRing (Turn σ R) :=
  inferInstanceAs (CommRing R)

instance algebra (σ : L ≃ₐ[K] L) (R : Type) [CommRing R] [Algebra L R] :
    Algebra L (Turn σ R) :=
  Algebra.compHom R σ.toRingEquiv.toRingHom

instance field (σ : L ≃ₐ[K] L) (E : Type) [Field E] : Field (Turn σ E) :=
  inferInstanceAs (Field E)

instance closed (σ : L ≃ₐ[K] L) (E : Type) [Field E] [IsAlgClosed E] :
    IsAlgClosed (Turn σ E) := inferInstanceAs (IsAlgClosed E)

def val (σ : L ≃ₐ[K] L) (R : Type) [CommRing R] : Turn σ R ≃+* R := RingEquiv.refl R

theorem semi (σ : L ≃ₐ[K] L) (R : Type) [CommRing R] [Algebra L R] :
    Semi σ (val σ R) := fun _ => rfl

theorem reverse (σ : L ≃ₐ[K] L) (R : Type) [CommRing R] [Algebra L R] :
    Semi σ (val σ.symm R).symm := (semi σ.symm R).symm

def map (σ : L ≃ₐ[K] L) (p : R →ₐ[L] S) : Turn σ R →ₐ[L] Turn σ S :=
  (semi σ R).symm.map (semi σ S).symm p

theorem map_apply (σ : L ≃ₐ[K] L) (p : R →ₐ[L] S) (x : Turn σ R) :
    val σ S (map σ p x) = p (val σ R x) := rfl

end Turn


end
end PhaseTwo.CoverTwist
