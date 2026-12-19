import CharTwo.Evaluation
import CharTwo.BarChain
import CharTwo.VertexGrading
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Polynomial cochains for a restricted Lie subspace of an associative algebra

One chooses a basis of a space linearly embedded in a possibly nonunital
algebra. Closure under squaring in characteristic two suffices. We compute
the polynomial vector field of the associative square. Its independence
from the auxiliary projection is an identity of polynomials, even over
finite fields.
-/
namespace CharTwo
noncomputable section
open MvPolynomial
set_option autoImplicit false

structure Restricted (K W V ι : Type) [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] where
  basis : Module.Basis ι K W
  incl : W →ₗ[K] V
  inj : Function.Injective incl
  square : ∀ x, incl x * incl x ∈ LinearMap.range incl

namespace Restricted
variable {K W V ι : Type} [Field K] [AddCommGroup W] [Module K W]
    [NonUnitalRing V] [Module K V] (P : Restricted K W V ι)

def v (i : ι) : V := P.incl (P.basis i)

theorem bracket (x y : W) :
    P.incl x * P.incl y + P.incl y * P.incl x ∈ LinearMap.range P.incl := by
  have h := (LinearMap.range P.incl).sub_mem (P.square (x + y))
    ((LinearMap.range P.incl).add_mem (P.square x) (P.square y))
  rw [map_add, add_mul, mul_add, mul_add, add_comm (P.incl y * P.incl x),
    add_add_add_comm, add_sub_cancel_left] at h
  exact h

theorem span : Submodule.span K (Set.range P.v) = LinearMap.range P.incl := by
  rw [show Set.range P.v = P.incl '' Set.range P.basis from (Set.range_comp _ _),
    ← Submodule.map_span, P.basis.span_eq, Submodule.map_top]

theorem square_span (i : ι) : P.v i * P.v i ∈ Submodule.span K (Set.range P.v) :=
  P.span.symm ▸ P.square (P.basis i)

theorem bracket_span (i j : ι) :
    P.v i * P.v j + P.v j * P.v i ∈ Submodule.span K (Set.range P.v) := by
  rw [P.span]
  exact P.bracket _ _

def proj : V →ₗ[K] W :=
  (P.incl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr P.inj)).choose

@[simp] theorem proj_incl (x : W) : P.proj (P.incl x) = x :=
  LinearMap.congr_fun
    (P.incl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr P.inj)).choose_spec x

def coord (i : ι) : V →ₗ[K] K := (P.basis.coord i).comp P.proj

@[simp] theorem coord_v [DecidableEq ι] (i j : ι) : P.coord i (P.v j) = if j = i then 1 else 0 := by
  simp [coord, v, Module.Basis.coord_apply, Finsupp.single_apply]

variable [Fintype ι]

/-- The quadratic polynomial obtained by pairing the universal square with a functional. -/
def quad (f : V →ₗ[K] K) : MvPolynomial ι K :=
  ∑ i, ∑ j, X i * X j * C (f (P.v i * P.v j))

theorem quad_homogeneous (f : V →ₗ[K] K) : (P.quad f).IsHomogeneous 2 := by
  apply IsHomogeneous.sum
  intro i _
  apply IsHomogeneous.sum
  intro j _
  exact ((isHomogeneous_X K i).mul (isHomogeneous_X K j)).mul (isHomogeneous_C _ _)

/-- A functional vanishing on the chosen subspace kills the full generic
square. Swapping two indices cancels all off-diagonal terms. -/
theorem quad_zero (f : V →ₗ[K] K) (hf : ∀ x, f (P.incl x) = 0) : P.quad f = 0 := by
  have vanish : ∀ x ∈ LinearMap.range P.incl, f x = 0 := by
    rintro _ ⟨a, rfl⟩
    exact hf a
  let r : ι × ι → MvPolynomial ι K := fun p => X p.1 * X p.2 * C (f (P.v p.1 * P.v p.2))
  have h : ∑ p, r p = 0 := by
    apply Finset.sum_involution (fun p _ => p.swap)
    · rintro ⟨i, j⟩ _
      have h' : f (P.v i * P.v j + P.v j * P.v i) = 0 := vanish _ (P.bracket _ _)
      change X i * X j * C (f (P.v i * P.v j)) + X j * X i * C (f (P.v j * P.v i)) = 0
      rw [mul_comm (X j) (X i), ← mul_add, ← map_add, ← map_add, h', map_zero, mul_zero]
    · rintro ⟨i,j⟩ _ hn he
      have h' : j = i := congrArg Prod.fst he
      subst j
      apply hn
      change X i * X i * C (f (P.v i * P.v i)) = 0
      rw [vanish (P.v i * P.v i) (P.square (P.basis i)), map_zero, mul_zero]
    · intro p _
      exact Prod.swap_swap _
    · intro p _
      exact Finset.mem_univ _
  rw [Fintype.sum_prod_type] at h
  exact h

theorem quad_congr (f g : V →ₗ[K] K) (h : ∀ x, f (P.incl x) = g (P.incl x)) :
    P.quad f = P.quad g := by
  have hz := P.quad_zero (f - g) fun x => sub_eq_zero.mpr (h x)
  simp only [quad, LinearMap.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib] at hz
  exact sub_eq_zero.mp hz

/-- Derivation of the polynomial algebra with the prescribed values on generators. -/
def der : Derivation K (MvPolynomial ι K) (MvPolynomial ι K) :=
  mkDerivation K (fun i => P.quad (P.coord i))

@[simp] theorem der_X (i : ι) : P.der (X i) = P.quad (P.coord i) :=
  mkDerivation_X K _ i

theorem expansion (x : V) (f : V →ₗ[K] K) :
    ∑ i, P.coord i x * f (P.v i) = f (P.incl (P.proj x)) := by
  have h := congrArg f (congrArg P.incl (P.basis.sum_repr (P.proj x)))
  simpa only [map_sum, map_smul, smul_eq_mul, coord, v, LinearMap.comp_apply,
    Module.Basis.coord_apply] using h

theorem compatible (f : V →ₗ[K] K) :
    ∑ i, P.der (X i) * C (f (P.v i)) = P.quad f := by
  calc
    _ = P.quad ((f.comp P.incl).comp P.proj) := by
      simp only [der_X, quad, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum, P.expansion, LinearMap.comp_apply]
    _ = _ := P.quad_congr _ _ (by intro x; simp)

theorem der_mul (a b : MvPolynomial ι K) : P.der (a * b) = a * P.der b + b * P.der a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

@[simp] theorem der_C (c : K) : P.der (C c) = 0 := by
  rw [C_eq_algebraMap, Derivation.map_algebraMap]

variable [IsScalarTower K V V] [SMulCommClass K V V]

theorem der_quad (f : V →ₗ[K] K) :
    P.der (P.quad f) =
      (∑ i, X i * P.quad (f.comp (LinearMap.mulLeft K (P.v i)))) +
      (∑ j, X j * P.quad (f.comp (LinearMap.mulRight K (P.v j)))) := by
  conv_lhs => unfold quad
  simp only [map_sum, P.der_mul, P.der_C, mul_zero, zero_add, mul_comm (C _),
    add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← P.compatible, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_assoc _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← P.compatible, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact mul_assoc _ _ _

/-- Both terms differentiate to the same universal cube. This proof uses
associativity before cancellation, with no hypothesis on the size of K. -/
theorem cube (f : V →ₗ[K] K) :
    (∑ i, X i * P.quad (f.comp (LinearMap.mulLeft K (P.v i)))) =
      ∑ j, X j * P.quad (f.comp (LinearMap.mulRight K (P.v j))) := by
  simp only [quad, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext i
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  change X i * (X j * X k * C (f (P.v i * (P.v j * P.v k)))) =
    X k * (X i * X j * C (f (P.v i * P.v j * P.v k)))
  rw [mul_assoc (P.v i)]
  ring

variable [CharP K 2]

theorem der_sq (x : MvPolynomial ι K) : P.der (P.der x) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [der_C, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
  | mul_X x i hx =>
    have hi : P.der (P.der (X i)) = 0 := by
      rw [der_X, der_quad, P.cube, twice K]
    rw [P.der_mul, map_add, P.der_mul, P.der_mul, hx, hi, mul_zero, mul_zero,
      zero_add, zero_add, mul_comm, twice K]

/-- The polynomial differential computing restricted cohomology. -/
def D : Differential K (MvPolynomial ι K) := ⟨P.der, P.der_sq⟩

theorem quadratic : Vertex.Quadratic P.D :=
  fun i => by change (P.der (X i)).IsHomogeneous 2; rw [der_X]; exact P.quad_homogeneous _

theorem squareCompatible : Bar.SquareCompatible P.v P.D := P.compatible

/-- Diagonal substitution in normalized bar cochains, now an algebra map
on cohomology with no compatibility premise. -/
def comparison : Bar.H K V →ₐ[K] P.D.H :=
  Bar.compare P.v P.D P.squareCompatible

theorem comparison_graded {p : ℕ} {x : Bar.H K V} (h : x ∈ Bar.degree K V p) :
    P.comparison x ∈ P.D.piece (homogeneousSubmodule ι K p) :=
  Bar.compare_mem P.v P.D P.squareCompatible h

end Restricted
end
end CharTwo
