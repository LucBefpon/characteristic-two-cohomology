import CharTwo.BarNerveRestriction

/-!
# Augmentation-zero expansions of scheme points
The difference of a point and the identity (as linear functionals)
is the argument seen by a normalized cochain.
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

def reducedFunctional (G : AffineGroup K A) (i : Fin (Module.finrank K A)) : IdealSpace G :=
  Resolution.reduced (Dual.augmentation G) (functional G i)

omit [Module.Finite K A] in
theorem reduced_lin (u : G.Dual) (a : A) :
    (Resolution.reduced (Dual.augmentation G) u).val.lin a =
      u.lin (a - algebraMap K A (G.ε a)) := by
  rw [Resolution.reduced_val, Dual.lin_sub, LinearMap.sub_apply, Dual.algebraMap_lin,
    Dual.augmentation_apply, Algebra.algebraMap_eq_smul_one, map_sub, map_smul,
    smul_eq_mul, mul_comm]

theorem reduced_point (x : G.Point R) (a : A) :
    (∑ i, (reducedFunctional G i).val.lin a • x.eval (bvec K A i)) =
      x.eval a - algebraMap K R (G.ε a) := by
  rw [← x.eval.commutes, ← map_sub, point_expand]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [reducedFunctional, reduced_lin, Algebra.smul_def, mul_comm]

theorem eval_realize_nil (f : BarSpace G) :
    (realizeBar G f).eval ([] : List (G.Point R)) = algebraMap K R (f []) := rfl

theorem eval_realize_cons (x : G.Point R) (l : List (G.Point R)) (f : BarSpace G) :
    (realizeBar G f).eval (x::l) =
      ∑ i, x.eval (bvec K A i) * (realizeBar G (shift (reducedFunctional G i) f)).eval l :=
  value_cons x l (inc (Dual.augmentation G) f)

theorem eval_realize_expand (u : IdealSpace G) (l : List (G.Point R)) (f : BarSpace G) :
    (realizeBar G (shift u f)).eval l =
      ∑ i, algebraMap K R (u.val.lin (bvec K A i)) *
        (realizeBar G (shift (reducedFunctional G i) f)).eval l := by
  have h := value_expand u.val l (inc (Dual.augmentation G) f)
  rw [shift_inc, reduced_val] at h
  exact h

theorem eval_realize_split {ι : Type} [Fintype ι] (x : G.Point R)
    (u : ι → IdealSpace G) (c : ι → R)
    (hx : ∀ a, x.eval a - algebraMap K R (G.ε a) =
      ∑ i, c i * algebraMap K R ((u i).val.lin a))
    (l : List (G.Point R)) (f : BarSpace G) :
    (realizeBar G f).eval (x::l) =
      ∑ i, c i * (realizeBar G (shift (u i) f)).eval l := by
  have e : (realizeBar G f).eval (1::l) = 0 :=
    ((mem_normal_iff _).mp (show realizeBar G f ∈ normal G from ⟨f,rfl⟩)) [] l
  rw [← sub_zero ((realizeBar G f).eval _), ← e, eval_realize_cons, eval_realize_cons,
    ← Finset.sum_sub_distrib]
  simp only [Point.one_eval, ← sub_mul, hx, Finset.sum_mul, eval_realize_expand (u _),
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]


end
end CharTwo.Bar.Nerve
