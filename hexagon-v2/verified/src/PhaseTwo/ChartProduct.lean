import PhaseTwo.ChartAffine
import PhaseTwo.ChartCount

/-! # Iterating products with affine space -/
namespace PhaseTwo.Chart
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open PhaseTwo.Multiplicity PhaseTwo.Rep PhaseTwo.Residual
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B R D : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing D] [Algebra K D] {G : AffineGroup K A} {N : AffineGroup K B}

open CharTwo.ExtensionA204.IntegrationDischarge
variable {S C : Type} [CommRing S] [Algebra K S] [CommRing C] [Algebra K C]
variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}
    {f : R →ₐ[K] B} {g : B →ₐ[K] C}

open MvPolynomial
variable {ι : Type} {m n : ℕ}

theorem split_origin (y : B →ₐ[K] K) (m n : ℕ) :
    (origin (origin y n) m).comp
      ((sumAlgEquiv B (Fin m) (Fin n)).restrictScalars K).toAlgHom = originAt y (Fin m) n := by
  apply poly_ext
  · intro r
    change origin (origin y n) m (sumAlgEquiv B (Fin m) (Fin n) (algebraMap B _ r)) =
      poly y (0 : Fin m ⊕ Fin n → K) (MvPolynomial.C r)
    rw [AlgEquiv.commutes,poly_C]
    change origin (origin y n) m (MvPolynomial.C (MvPolynomial.C r)) = _
    rw [origin_C,origin_C]
  intro i
  change origin (origin y n) m (sumAlgEquiv B (Fin m) (Fin n) (X i)) =
    poly y (0 : Fin m ⊕ Fin n → K) (X i)
  rw [poly_X]
  cases i with
  | inl i => rw [sumAlgEquiv_X_inl,origin_X];rfl
  | inr i => rw [sumAlgEquiv_X_inr,origin_C,origin_X];rfl

theorem ModelAt.flatten (h : ModelAt x (origin (origin y n) m)) :
    ModelAt x (origin y (m+n)) := by
  let e := (sumAlgEquiv B (Fin m) (Fin n)).restrictScalars K
  have he : (originAt y (Fin m) n).comp e.symm.toAlgHom = origin (origin y n) m := by
    rw [← split_origin]
    exact AlgHom.ext fun a => congrArg (origin (origin y n) m) (e.apply_symm_apply a)
  exact count_model (h.source_equiv e.symm he) (by rw [Fintype.card_sum,Fintype.card_fin,
    Fintype.card_fin])

theorem ModelAt.products (h : ModelAt x (origin y m)) (h' : ModelAt y (origin z n)) :
    ModelAt x (origin z (m+n)) :=
  (h.trans (h'.polynomial m)).flatten

theorem ModelAt.zero (x : R →ₐ[K] K) : ModelAt x (origin x 0) := by
  let e := (isEmptyAlgEquiv R (Fin 0)).restrictScalars K
  apply (ModelAt.refl x).source_equiv e.symm
  rw [← origin_zero]
  exact AlgHom.ext fun a => congrArg x (e.apply_symm_apply a)


end
end PhaseTwo.Chart
