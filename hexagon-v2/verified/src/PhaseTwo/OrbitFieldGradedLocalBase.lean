import PhaseTwo.OrbitFieldLengthLift
import PhaseTwo.MultiplicityPieces
import PhaseTwo.GaloisProjectionSubmodule
import CharTwo.ScalarGraded

/-! # Full tangent algebras at rational points under scalar extension -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    {j : A →+* B} (h : Scalar.Extends K L j) (p : A →ₐ[K] K)
open OrbitFieldLength

def adicMap : Tangent (RingHom.ker p) →+* Tangent (RingHom.ker (lift h p)) :=
  Scalar.graded j (show ∀ r, (adic (RingHom.ker p) r).map j =
    adic (RingHom.ker (lift h p)) r from power_base h p)

theorem adic_extends : Scalar.Extends K L (adicMap h p) :=
  h.graded (show ∀ r, (adic (RingHom.ker p) r).map j =
    adic (RingHom.ker (lift h p)) r from power_base h p)

def gradedEquiv : L ⊗[K] Tangent (RingHom.ker p) ≃ₐ[L] Tangent (RingHom.ker (lift h p)) :=
  (adic_extends h p).equiv

theorem gradedEquiv_tmul (z : L) (x : Tangent (RingHom.ker p)) :
    gradedEquiv h p (z ⊗ₜ[K] x) = z • adicMap h p x :=
  (adic_extends h p).equiv_tmul z x

theorem gradedEquiv_term (z : L) (r : ℕ) (x : A) (hx : x ∈ (RingHom.ker p)^r) :
    gradedEquiv h p (z ⊗ₜ[K] term (adic (RingHom.ker p)) r x hx) =
      z • term (adic (RingHom.ker (lift h p))) r (j x)
        (show j x ∈ (RingHom.ker (lift h p))^r by
          rw [← power_base h p]; exact Ideal.mem_map_of_mem j hx) := by
  rw [gradedEquiv_tmul,adicMap,Scalar.graded_term]

theorem gradedEquiv_proj (r : ℕ) (x : L ⊗[K] Tangent (RingHom.ker p)) :
    (projectionLinear L (adic (RingHom.ker (lift h p))) r) (gradedEquiv h p x) =
      gradedEquiv h p ((projectionLinear K (adic (RingHom.ker p)) r).baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    rw [LinearMap.baseChange_tmul,gradedEquiv_tmul,gradedEquiv_tmul,map_smul]
    exact congrArg (z • ·) (Scalar.graded_proj _ _ _ _)

theorem gradedEquiv_piece (r : ℕ) (x : L ⊗[K] Tangent (RingHom.ker p)) :
    gradedEquiv h p x ∈ piece L (RingHom.ker (lift h p)) r ↔
      x ∈ (piece K (RingHom.ker p) r).baseChange L := by
  rw [piece,piece,GaloisProjection.range_base]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨y,rfl⟩ := (gradedEquiv h p).surjective v
    rw [gradedEquiv_proj] at hv
    exact ⟨y,(gradedEquiv h p).injective hv⟩
  rintro ⟨y,rfl⟩
  exact ⟨_,gradedEquiv_proj h p r y⟩

end
end PhaseTwo.OrbitFieldGradedLocal
