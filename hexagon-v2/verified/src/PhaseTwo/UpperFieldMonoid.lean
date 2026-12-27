import CharTwo.VertexUpperScheme
import CharTwo.Untwist

/-! # Retwisting the coefficient field of a monoid algebra -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}

variable [CharP K 2] [IsAlgClosed K] {M : Type} [AddCommMonoid M]
    {P : Subalgebra K R} {Q : Subalgebra K (Untwist K R)}
    (h : ∀ x : R, Untwist.of K R x ∈ Q ↔ x ∈ P)

def untwist : P ≃+* Q where
  toFun x := ⟨Untwist.of K R x.val,(h x.val).mpr x.property⟩
  invFun y := ⟨Untwist.val y.val,(h _).mp y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

omit [IsAlgClosed K] in
theorem untwist_scalar (c : K) :
    untwist h (algebraMap K P (c^2)) = algebraMap K Q c := rfl

open AddMonoidAlgebra

def coeffSquare (K M : Type) [Field K] [CharP K 2] [IsAlgClosed K] [AddCommMonoid M] :
    AddMonoidAlgebra K M ≃+* AddMonoidAlgebra K M :=
  mapRingEquiv M (frobeniusEquiv K 2)

theorem coeffSquare_apply (x : AddMonoidAlgebra K M) (i : M) :
    (coeffSquare K M x).coeff i = (x.coeff i)^2 :=
  coeff_mapRingEquiv (frobeniusEquiv K 2) x i

theorem coeffSquare_scalar (c : K) :
    coeffSquare K M (algebraMap K (AddMonoidAlgebra K M) c) =
      algebraMap K (AddMonoidAlgebra K M) (c^2) := by
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
  have h1 := map_one (coeffSquare K M)
  nth_rw 2 [← h1]
  ext i
  rw [coeffSquare_apply,coeff_smul_apply,coeff_smul_apply,coeffSquare_apply,
    smul_eq_mul,smul_eq_mul,mul_pow]

variable (d : Q ≃ₐ[K] AddMonoidAlgebra K M)

def retwist : P ≃ₐ[K] AddMonoidAlgebra K M :=
  AlgEquiv.ofRingEquiv (f := ((untwist h).trans d.toRingEquiv).trans (coeffSquare K M))
    fun c => by
      obtain ⟨a,ha⟩ := (frobeniusEquiv K 2).surjective c
      change a^2 = c at ha
      subst c
      change coeffSquare K M (d (untwist h (algebraMap K P (a^2)))) = _
      rw [untwist_scalar,d.commutes,coeffSquare_scalar]

theorem retwist_coeff (x : P) (i : M) :
    (retwist h d x).coeff i = (d (untwist h x)).coeff i ^ 2 :=
  coeffSquare_apply _ _

end PhaseTwo.UpperField
