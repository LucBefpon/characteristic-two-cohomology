import PhaseTwo.UpperFieldUnipotent
import CharTwo.SymbolAdjunctionCoefficient

/-! # Descent of fixed vectors through an arbitrary field extension -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}

variable {C : Type} [CommRing C] [Algebra K C] {D : AffineGroup K C}
    {v : H.Hom G} {f : D.Hom G}
variable {L : Type} [Field L] [Algebra K L] {M : Type} [AddCommGroup M] [Module K M]
    (V : G.Representation M)
open Representation

theorem coefficient_action (l : M →ₗ[K] K) (g : (G.extendField L).Point L)
    (x : L ⊗[K] M) :
    g.eval ((V.coeff l).baseChange L x) =
      scalar L l (V.onTest L (G.restrictPoint L L g) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul c m =>
    rw [LinearMap.baseChange_tmul,← Scalar.smul_one,map_smul,← G.restrictPoint_eval,
      V.coeff_test,V.onTest_tmul,V.onTest_tmul,one_smul,map_smul]

theorem coefficient_fixed (s : (G.extendField L).separating) {x : L ⊗[K] M}
    (h : ∀ g, V.onTest L (G.restrictPoint L L g) x = x) (l : M →ₗ[K] K) :
    (V.coeff l).baseChange L x = scalar L l x ⊗ₜ[K] (1:A) := by
  apply s
  intro g
  rw [coefficient_action V]
  rw [h,← Scalar.smul_one,map_smul,← Algebra.TensorProduct.one_def,map_one,
    smul_eq_mul,mul_one]

theorem coefficient_slice (l : M →ₗ[K] K) (p : L →ₗ[K] K) (x : L ⊗[K] M) :
    V.coeff l (slice p x) = slice p ((V.coeff l).baseChange L x) ∧
    l (slice p x) = p (scalar L l x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx.1,hx.2,hy.1,hy.2,and_self]
  | tmul c m =>
    rw [slice_tmul,map_smul,map_smul,LinearMap.baseChange_tmul,slice_tmul,scalar_tmul,map_smul,
      smul_eq_mul,smul_eq_mul,mul_comm]
    exact ⟨rfl,rfl⟩

theorem slice_fixed (s : (G.extendField L).separating) {x : L ⊗[K] M}
    (h : ∀ g, V.onTest L (G.restrictPoint L L g) x = x) (p : L →ₗ[K] K) :
    V.coact (slice p x) = slice p x ⊗ₜ[K] (1:A) := by
  apply slice_ext
  intro l
  change V.coeff l (slice p x) = _
  obtain ⟨a,b⟩ := coefficient_slice V l p x
  rw [a,coefficient_fixed V s h,slice_tmul,slice_tmul,b]

end PhaseTwo.UpperField
