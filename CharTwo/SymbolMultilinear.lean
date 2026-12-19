import CharTwo.SymbolFaithful
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Multilinear tensors as finite regular representations

The tensor coordinates used for the flag variety are values of a
multilinear form on tuples of basis vectors. Under the contragredient
action each such coordinate is a sum of products of matrix entries.
-/
namespace CharTwo.Projective
open Symbol AffineGroup
noncomputable section
set_option autoImplicit false

abbrev Form (K V I : Type) [Field K] [AddCommGroup V] [Module K V] :=
  (Π (_ : I), V) →ₘₗ[K] K

namespace Form
variable {K V I H A J : Type} [Field K] [AddCommGroup V] [Module K V] [Group H]
    [CommRing A] [Algebra K A] {G : AffineGroup K A}

def atTuple (x : I → V) : Form K V I →ₗ[K] K where
  toFun y := y x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficients (I : Type) (b : Module.Basis J K V) : Form K V I →ₗ[K] (I → J) → K :=
  LinearMap.pi fun u => atTuple (fun i => b (u i))

theorem coefficients_injective (I : Type) [Finite I] (b : Module.Basis J K V) :
    Function.Injective (coefficients I b) := fun _ _ he =>
  Module.Basis.ext_multilinear (fun _ => b) (fun u => congrFun he u)

theorem finite (K V I : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [Finite I] : Module.Finite K (Form K V I) :=
  Module.Finite.of_injective (coefficients I (Module.finBasis K V)) (coefficients_injective _ _)

def act (I : Type) (π : Action K H V) : Action K H (Form K V I) where
  toFun g := MultilinearMap.compLinearMapₗ (fun _ => π g⁻¹)
  map_one' := by
    rw [inv_one,map_one]
    rfl
  map_mul' g k := by
    rw [mul_inv_rev,map_mul]
    rfl

theorem act_apply (π : Action K H V) (g : H) (y : Form K V I) (x : I → V) :
    act I π g y x = y (π g⁻¹ ∘ x) := rfl

variable [Module.Finite K V] [Fintype I] {π : Action K (G.Point K) V}
    (reg : Flag.RegularCoefficients π)
include reg

theorem regular_at (y : Form K V I) (x : I → V) :
    ∃ a : A, ∀ g : G.Point K, g.eval a = act I π g y x := by
  classical
  let b := Module.finBasis K V
  let J := Fin (Module.finrank K V)
  choose a ha using fun i : I => fun j : J => reg (b.coord j) (x i)
  let v (s : I → J) := y (fun i => b (s i))
  refine ⟨∑ s : I → J, v s • ∏ i, G.σ (a i (s i)),fun g => ?_⟩
  let d (i : I) (j : J) := b.repr (π g⁻¹ (x i)) j
  have he : π g⁻¹ ∘ x = fun i => ∑ j : J, d i j • b j := funext fun i => (b.sum_repr _).symm
  rw [act_apply,he,MultilinearMap.map_sum y (fun i j => d i j • b j),map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MultilinearMap.map_smul_univ y (fun i => d i (s i)) (fun i => b (s i)),map_smul,map_prod,
    smul_eq_mul,smul_eq_mul,mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← Point.inv_eval,ha];rfl

theorem regular (I : Type) [Fintype I] : Flag.RegularCoefficients (act I π) := by
  classical
  intro e y
  let b := Module.finBasis K V
  let J := Fin (Module.finrank K V)
  let B := Pi.basisFun K (I → J)
  obtain ⟨r,hr⟩ := (coefficients I b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (coefficients_injective _ _))
  choose a ha using fun u : I → J => regular_at reg y (fun i => b (u i))
  refine ⟨∑ u : I → J, e (r (B u)) • a u,fun g => ?_⟩
  have he : ∑ u : I → J, act I π g y (fun i => b (u i)) • r (B u) = act I π g y := by
    have hh := congrArg r (B.sum_repr (coefficients I b (act I π g y)))
    rw [map_sum,← LinearMap.comp_apply r (coefficients I b),hr,LinearMap.id_apply] at hh
    simp only [B,map_smul,Pi.basisFun_repr] at hh
    exact hh
  have h' := congrArg e he
  rw [map_sum] at h'
  rw [map_sum,← h']
  exact Finset.sum_congr rfl fun u _ => by rw [map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

end Form
end
end CharTwo.Projective
