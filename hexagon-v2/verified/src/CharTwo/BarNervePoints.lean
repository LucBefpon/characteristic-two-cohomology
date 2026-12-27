import CharTwo.BarNerveEquiv

/-!
# Point evaluation and normalization on nonreduced test algebras
The first slot can be specialized using any expansion of its point.
Conversely a distribution evaluates it by slicing at a universal point.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

theorem point_expand (x : G.Point R) (a : A) :
    x.eval a = ∑ i, x.eval (bvec K A i) *
      algebraMap K R ((functional G i).lin a) := by
  have e := congrArg x.eval ((bvec K A).sum_repr a)
  rw [map_sum] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Algebra.smul_def, mul_comm]
  rw [functional, Dual.lin_ofLin, Module.Basis.dualBasis_apply]

theorem value_expand (u : G.Dual) (l : List (G.Point R)) (f : Cochain K G.Dual) :
    value l (shift u f) = ∑ i, algebraMap K R (u.lin (bvec K A i)) *
      value l (shift (functional G i) f) := by
  calc
    _ = value l (first f (∑ i, u.lin (bvec K A i) • functional G i)) := by
      rw [dual_expand]; rfl
    _ = _ := by simp only [map_sum, map_smul]; simp only [Algebra.smul_def]; rfl

theorem value_split {ι : Type} [Fintype ι] (x : G.Point R) (u : ι → G.Dual) (c : ι → R)
    (hx : ∀ a, x.eval a = ∑ i, c i * algebraMap K R ((u i).lin a))
    (l : List (G.Point R)) (f : Cochain K G.Dual) :
    value (x :: l) f = ∑ i, c i * value l (shift (u i) f) := by
  rw [value_cons]
  simp only [hx, Finset.sum_mul, value_expand (u _), Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem value_one_cons (l : List (G.Point R)) (f : Cochain K G.Dual) :
    value (1 :: l) f = value l (shift 1 f) := by
  rw [value_cons, value_expand]
  rfl

theorem value_over (x : G.Point R) (l : List (G.Point S)) (f : Cochain K G.Dual) :
    value (Point.extend (includeLeft : R →ₐ[K] R ⊗[K] S) x ::
      l.map (Point.extend (includeRight : S →ₐ[K] R ⊗[K] S))) f =
      ∑ i, x.eval (bvec K A i) ⊗ₜ[K] value l (shift (functional G i) f) := by
  rw [value_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [value_natural, Point.extend_eval, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul]

/-- A distribution evaluates the first argument by slicing at the universal point. -/
theorem slice_value (u : G.Dual) (l : List (G.Point R)) (f : Cochain K G.Dual) :
    slice u.lin (value (Point.extend (includeLeft : A →ₐ[K] A ⊗[K] R) G.generic ::
      l.map (Point.extend (includeRight : R →ₐ[K] A ⊗[K] R))) f) = value l (shift u f) := by
  rw [value_over, map_sum, value_expand]
  simp only [slice_tmul, generic_eval, Algebra.smul_def]

theorem test_normalized_shift {f : Cochain K G.Dual} (h : (functions G f).Normalized)
    (u : G.Dual) : (functions G (shift u f)).Normalized := by
  intro R _ _ l r
  rw [eval_functions, ← slice_value]
  simp only [List.map_append, List.map_cons, map_one]
  exact (congrArg (slice u.lin) (h (_ :: _) _)).trans (map_zero _)

theorem functions_normalized (f : Cochain K G.Dual) :
    (functions G f).Normalized ↔ Normalized f := by
  constructor
  · intro h l r
    induction l generalizing f with
    | nil =>
      have e : shift 1 f = 0 := by
        apply value_ext
        intro R _ _ l
        rw [map_zero, ← value_one_cons]
        exact h [] l
      exact congrArg (fun g : Cochain K G.Dual => g r) e
    | cons u l ih => exact ih _ (test_normalized_shift h u)
  · intro h R _ _ l r
    rw [eval_functions]
    induction l generalizing f with
    | nil =>
      rw [List.nil_append, value_one_cons,
        show shift 1 f = 0 from Cochain.ext (h []), map_zero]
    | cons x l ih =>
      rw [List.cons_append, value_cons]
      exact Finset.sum_eq_zero (fun i _ => by rw [ih _ (h.shift _), mul_zero])


end
end CharTwo.Bar.Nerve
