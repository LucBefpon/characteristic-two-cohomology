import PhaseTwo.CoverPerfect
import PhaseTwo.RegularLiftDefect

/-!
# Regular functions with values in the double tensor product

The span of the regular functions using the right embedding of L
is exactly L ⊗[K] B. The left embedding of L acts on its coefficients.
-/
namespace PhaseTwo.CoverField
noncomputable section
open CharTwo CharTwo.AffineGroup CoverTwist DerivedCover
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra L B]
    [Algebra K B] [IsScalarTower K L B]
    {H : AffineGroup K A} {Y : AffineGroup L B}
    {π : Y.Hom (H.extendField L)} {σ τ : L ≃ₐ[K] L}

open _root_.PhaseTwo.RegularLift

def rightScalar (K L : Type) [Field K] [Field L] [Algebra K L] : L →+* L ⊗[K] L :=
  (includeRight : L →ₐ[K] L ⊗[K] L).toRingHom

def sample (K : Type) [Field K] [Algebra K L] [Algebra K B] [IsScalarTower K L B]
    (x : Y.Point L) : L ⊗[K] B →ₐ[L] L ⊗[K] L :=
  tensorMap L (x.eval.restrictScalars K)

theorem sample_tmul (x : Y.Point L) (l : L) (b : B) :
    sample K x (l ⊗ₜ[K] b) = l ⊗ₜ[K] x.eval b := tensorMap_tmul _ _ _ _

theorem sample_ext (hy : Y.separating) {a b : L ⊗[K] B}
    (he : ∀ x : Y.Point L, sample K x a = sample K x b) : a = b :=
  tensor_detect (fun x : Y.Point L => x.eval.restrictScalars K)
    (fun _ _ h => hy h) he

theorem sample_mem (Y : AffineGroup L B) (z : L ⊗[K] B) :
    (fun x : Y.Point L => sample K x z) ∈ values (points Y) (rightScalar K L) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add]; exact Subalgebra.add_mem _ ha hb
  | tmul l b =>
    have he (x : Y.Point L) : sample K x (l ⊗ₜ[K] b) =
        (l ⊗ₜ[K] (1 : L)) * rightScalar K L (points Y x b) := by
      rw [sample_tmul]
      change _ = _ * ((1 : L) ⊗ₜ[K] x.eval b)
      rw [tmul_mul_tmul,mul_one,one_mul]
    simp only [he]
    exact Subalgebra.mul_mem _ (constant (points Y) (rightScalar K L) (l ⊗ₜ[K] 1))
      (value (points Y) (rightScalar K L) b)

theorem sample_constant (x : Y.Point L) (c : L ⊗[K] L) :
    sample K x (tensorMap L (IsScalarTower.toAlgHom K L B) c) = c := by
  induction c using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul l r =>
    rw [tensorMap_tmul,sample_tmul]
    change l ⊗ₜ[K] x.eval (algebraMap L B r) = _
    rw [x.eval.commutes,Algebra.algebraMap_self_apply]

theorem sample_all {f : Y.Point L → L ⊗[K] L}
    (hf : f ∈ values (points Y) (rightScalar K L)) :
    ∃ z : L ⊗[K] B, ∀ x, sample K x z = f x := by
  change f ∈ forms (points Y) (rightScalar K L) at hf
  induction hf using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    exact ⟨1 ⊗ₜ[K] b,fun x => sample_tmul x 1 b⟩
  | zero => exact ⟨0,fun x => map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨z,hz⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨z+w,fun x => by rw [map_add,hz,hw,Pi.add_apply]⟩
  | smul c a _ ha =>
    obtain ⟨z,hz⟩ := ha
    exact ⟨tensorMap L (IsScalarTower.toAlgHom K L B) c * z,fun x => by
      rw [map_mul,sample_constant,hz,Pi.smul_apply,smul_eq_mul]⟩

def sampleMap (K : Type) [Field K] [Algebra K L] [Algebra K B] [IsScalarTower K L B]
    (Y : AffineGroup L B) : L ⊗[K] B →ₐ[L] values (points Y) (rightScalar K L) where
  toFun b := ⟨_,sample_mem Y b⟩
  map_zero' := Subtype.ext (funext fun x => map_zero (sample K x))
  map_one' := Subtype.ext (funext fun x => map_one (sample K x))
  map_add' a b := Subtype.ext (funext fun x => map_add (sample K x) a b)
  map_mul' a b := Subtype.ext (funext fun x => map_mul (sample K x) a b)
  commutes' l := Subtype.ext (funext fun x => (sample K x).commutes l)

theorem sample_bijective (hy : Y.separating) : Function.Bijective (sampleMap K Y) := by
  refine ⟨fun _ _ h => sample_ext hy (fun x => congrFun (congrArg Subtype.val h) x),fun f => ?_⟩
  obtain ⟨z,hz⟩ := sample_all f.property
  exact ⟨z,Subtype.ext (funext hz)⟩

end
end PhaseTwo.CoverField
