import PhaseTwo.ManuscriptSpringerProject

/-!
# Polynomial curves testing all geometric functions at the identity
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

namespace Descent
open CharTwo.AffineGroup.Point Algebra.TensorProduct Polynomial
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path PhaseTwo.Manuscript.Forms
open scoped Polynomial
variable {D : IntermediateField K L} {F : (G.extendField L).Flag} {d : F.Data}
    {b : F.P} {y : (G.extendField L).Point L} {P : (G.extendField L).Point L[X]}

def Curve (D : IntermediateField K L) (e : A →ₐ[K] K)
    (q : L ⊗[K] A →ₐ[L] L[X]) : Prop :=
  (∀ z, (q z).eval 0 = origin L e z) ∧
    ∀ (a : A) (t : L), t ∈ D → (q ((1:L) ⊗ₜ[K] a)).eval t ∈ D

def DenseCurves (D : IntermediateField K L) (e : A →ₐ[K] K) : Prop :=
  ∀ z : L ⊗[K] A, (∀ q : L ⊗[K] A →ₐ[L] L[X], Curve D e q → (q z).eval 1 = 0) →
    ∀ f : L ⊗[K] A →ₐ[L] L, f z = 0

variable {e : A →ₐ[K] K} {q : L ⊗[K] A →ₐ[L] L[X]}

theorem Curve.endpoint (hq : Curve D e q) (ℓ : L →ₗ[D] D) (z : L ⊗[K] A) :
    (q (inc D A (project ℓ z))).eval 1 = (ℓ ((q z).eval 1) : L) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,eval_add,hx,hy,IntermediateField.coe_add]
  | tmul c a =>
    let w : D := ⟨_,hq.2 a 1 D.one_mem⟩
    rw [project_tmul,inc_tmul,Scalar.map_tmul,Scalar.map_tmul L q c,eval_smul,eval_smul]
    change (ℓ c : L) * (w:L) = (ℓ (c * (w:L)) : L)
    rw [mul_comm c,show (w:L)*c = w • c from rfl,map_smul,smul_eq_mul]
    exact mul_comm _ _

theorem Curve.retract (hq : Curve D e q) (ℓ : L →ₗ[D] D) (hl : ℓ 1 = 1)
    {z : L ⊗[K] A} (hz : (q z).eval 1 ∈ D) :
    (q (inc D A (project ℓ z))).eval 1 = (q z).eval 1 := by
  rw [hq.endpoint]
  let c : D := ⟨_,hz⟩
  have he : ℓ (c:L) = c := by
    rw [show (c:L) = c • (1:L) from (mul_one (c : L)).symm,map_smul,hl,smul_eq_mul,mul_one]
  exact congrArg Subtype.val he

omit [Algebra K B] [Algebra K A] in
theorem reduced_test [IsReduced B] (u : B →+* A) (hu : Function.Injective u)
    {z : B} (hz : IsNilpotent (u z)) : z = 0 := by
  obtain ⟨n,hn⟩ := hz
  apply IsNilpotent.eq_zero
  exact ⟨n,hu (by rw [map_pow,map_zero]; exact hn)⟩

theorem inc_zero [Algebra.FiniteType K A] [IsAlgClosed L] [IsReduced (D ⊗[K] A)]
    {z : D ⊗[K] A} (h : ∀ f : L ⊗[K] A →ₐ[L] L, f (inc D A z) = 0) : z = 0 := by
  have hn : IsNilpotent (inc D A z) := by
    apply (Vertex.vanishes_iff_radical L ⊥ _).mp
    intro f _
    exact h f
  exact reduced_test (A := L ⊗[K] A) (B := D ⊗[K] A) (inc D A).toRingHom
    (inc_injective D) (z := z) hn

end Descent

end
end PhaseTwo.ManuscriptSpringer
