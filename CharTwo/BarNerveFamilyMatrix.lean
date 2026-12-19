import CharTwo.BarNerveFamily
import CharTwo.BarRelativeChain

/-!
# Matrix slices of a parameterized substitution
Applying a linear functional to the parameter coefficients amounts to
substitution of the same matrix in every distribution slot.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
variable {P T : Type} [CommRing P] [Algebra K P] [CommRing T] [Algebra K T]
  (φ : A →ₐ[K] A ⊗[K] P) (v : P →ₐ[K] R)

open Cochain

theorem slice_left_mul (u : R →ₗ[K] K) (r : R) (s : S) (t : R ⊗[K] S) :
    slice u ((r ⊗ₜ[K] s) * t) =
      s * slice (u.comp (LinearMap.mulLeft K r)) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, slice_tmul, slice_tmul, mul_smul_comm]
    rfl

variable [Module.Finite K A] {β : Type} [Fintype β] (b : Module.Basis β K (IdealSpace G))
  (q : IdealSpace G →ₗ[K] β → R)

theorem over_cons (h : MatrixMatch φ v b q) (h1 : over φ v (1 : G.Point S) = 1)
    (x : G.Point S) (l : List (G.Point (R ⊗[K] S))) (f : BarSpace G) :
    (realizeBar G f).eval (over φ v x :: l) =
      ∑ i, ∑ j, (q (reducedFunctional G i) j ⊗ₜ[K] x.eval (bvec K A i)) *
        (realizeBar G (shift (b j) f)).eval l := by
  let u : Fin (Module.finrank K A) × β → IdealSpace G := fun p => b p.2
  let c : Fin (Module.finrank K A) × β → R ⊗[K] S :=
    fun p => q (reducedFunctional G p.1) p.2 ⊗ₜ[K] x.eval (bvec K A p.1)
  have hx : ∀ a, (over φ v x).eval a - algebraMap K (R ⊗[K] S) (G.ε a) =
      ∑ p, c p * algebraMap K (R ⊗[K] S) ((u p).val.lin a) := by
    intro a
    rw [relative_expand φ v b q h h1, Fintype.sum_prod_type]
  rw [eval_realize_split _ u c hx, Fintype.sum_prod_type]

theorem slice_parameter (u : R →ₗ[K] K) (S : Type) [CommRing S] [Algebra K S] (c : K) :
    slice u (algebraMap K (R ⊗[K] S) c) = algebraMap K S (u (algebraMap K R c)) := by
  rw [← (includeLeft : R →ₐ[K] R ⊗[K] S).commutes,
    Algebra.TensorProduct.includeLeft_apply, slice_tmul, Algebra.smul_def, mul_one]

theorem slice_over (h : MatrixMatch φ v b q) (h1 : over φ v (1 : G.Point S) = 1)
    (u : R →ₗ[K] K) (l : List (G.Point S)) (f : BarSpace G) :
    slice u ((realizeBar G f).eval (l.map (over φ v))) =
      (realizeBar G (Relative.pull b q u f)).eval l := by
  induction l generalizing f u with
  | nil =>
    rw [List.map_nil, eval_realize_nil, slice_parameter, eval_realize_nil,
      Relative.pull_apply, Relative.value_nil]
  | cons x l ih =>
    rw [List.map_cons, over_cons φ v b q h h1, map_sum, eval_realize_cons]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Relative.pull_shift, map_sum, ← evalLinear_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [slice_left_mul, ih, evalLinear_apply]

theorem slice_familyCoeff (h : MatrixMatch φ v b q)
    (h1 : ∀ {S : Type} [CommRing S] [Algebra K S], over φ v (1 : G.Point S) = 1)
    (u : R →ₗ[K] K) (f : BarSpace G) (n : ℕ) :
    slice u (familyCoeff φ v (realizeBar G f) n) =
      (realizeBar G (Relative.pull b q u f)).coeff n := by
  rw [familyCoeff, slice_over φ v b q h h1, Regular.eval_generic]


end
end CharTwo.Bar.Nerve
