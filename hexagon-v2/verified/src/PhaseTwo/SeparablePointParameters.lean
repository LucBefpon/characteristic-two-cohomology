import CharTwo.BarJacobsonDual
import PhaseTwo.RepRegAffine
import PhaseTwo.RepJetInverse

/-! # Étale parameters over L selected among functions over K -/
namespace PhaseTwo.SeparablePoint
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A]
open MvPolynomial PhaseTwo.Rep PhaseTwo.Multiplicity

def test (x : L ⊗[K] A →ₐ[L] L) (a : A) : Module.Dual L (tangentSpace x) where
  toFun v := v.val (1 ⊗ₜ[K] a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (x : L ⊗[K] A →ₐ[L] L) [Module.Finite L (tangentSpace x)]

theorem span_test : Submodule.span L (Set.range (test x)) = ⊤ := by
  let : Module.Free L (tangentSpace x) := Module.Free.of_divisionRing L (tangentSpace x)
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  obtain ⟨v,rfl⟩ := (Module.evalEquiv L (tangentSpace x)).surjective f
  have h (a : A) : v.val (1 ⊗ₜ[K] a) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hf (test x a)
      (Submodule.subset_span (Set.mem_range_self a))
  have hv : v = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change v.val z = 0
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,ha,hb,add_zero]
    | tmul c a =>
      rw [show c ⊗ₜ[K] a = c • ((1:L) ⊗ₜ[K] a) by rw [TensorProduct.smul_tmul',
        smul_eq_mul,mul_one],map_smul,h,smul_zero]
  rw [hv,map_zero]

def parameters {n : ℕ} (L : Type) [Field L] [Algebra K L] (v : Fin n → A) :
    MvPolynomial (Fin n) L →ₐ[L] L ⊗[K] A := aeval (fun i => (1:L) ⊗ₜ[K] v i)

theorem chart :
    ∃ n : ℕ, ∃ v : Fin n → A, Function.Bijective (differential (parameters L v) x) := by
  classical
  let : Module.Free L (tangentSpace x) := Module.Free.of_divisionRing L (tangentSpace x)
  let n := Module.finrank L (Module.Dual L (tangentSpace x))
  obtain ⟨v,b,hb⟩ := Jacobson.basis_of_span (test x) (span_test x) (n := n) rfl
  let e := Module.evalEquiv L (tangentSpace x)
  let f := parameters (K := K) L v
  have ht (y : tangentSpace x) (i : Fin n) : e y (b i) = (differential f x y).val (X i) := by
    rw [hb,differential_apply,show f (X i) = (1:L) ⊗ₜ[K] v i from aeval_X _ _]
    rfl
  refine ⟨n,v,?_,?_⟩
  · intro y z he
    apply e.injective
    apply b.ext
    intro i
    rw [ht,ht,show differential f x y = differential f x z from he]
  intro w
  let l : Module.Dual L (Module.Dual L (tangentSpace x)) :=
    b.constr L (fun i => w.val (X i))
  let y := e.symm l
  have hv (i : Fin n) : (differential f x y).val (X i) = w.val (X i) := by
    rw [← ht,show e y = l from e.apply_symm_apply _,show l = _ from rfl,
      Module.Basis.constr_basis]
  refine ⟨y,?_⟩
  change differential f x y = w
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => rw [C_eq_algebraMap,tangent_scalar,tangent_scalar]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X p i hp => rw [(differential f x y).property,w.property,hp,hv]

end
end PhaseTwo.SeparablePoint
