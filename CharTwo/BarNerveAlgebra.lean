import CharTwo.BarNerveEvaluation
import CharTwo.BarNerveCupLists

/-!
# Conjugation respects the ordinary cup product
The algebra of cochains need not be commutative. The coaction is
nevertheless an algebra homomorphism for concatenation of arguments.
-/
namespace CharTwo.AffineGroup
noncomputable section
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
open Bar.Nerve
variable {K A R S T : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  (G : AffineGroup K A)

variable [Algebra.FiniteType K A]
attribute [local instance] finite_first

def nerveObserve (g : G.Point R) :
    G.FirstCochains ⊗[K] A →ₗ[K] List (G.firstGroup.Point R) → R where
  toFun t l := G.nerveEval g l t
  map_add' x y := funext fun l => map_add (G.nerveEval g l) x y
  map_smul' c t := funext fun l => map_smul (G.nerveEval g l) c t

theorem nerveObserve_tmul (g : G.Point R) (f : G.FirstCochains) (a : A) :
    G.nerveObserve g (f ⊗ₜ[K] a) = g.eval a • (f.eval (R := R)) := by
  funext l
  exact (G.nerveEval_tmul g l f a).trans (mul_comm _ _)

theorem nerveObserve_coact (g : G.Point R) (f : G.FirstCochains) :
    G.nerveObserve g (G.nerveRepresentation.coact f) =
      f.eval ∘ List.map (G.nerveConjugate g) := funext fun l => G.nerveEval_coact g l f

theorem nerveEval_mul (g : G.Point R) (l : List (G.firstGroup.Point R))
    (x y : G.FirstCochains ⊗[K] A) :
    G.nerveEval g l (x*y) = cup (G.nerveObserve g y) l (G.nerveObserve g x) := by
  induction x using TensorProduct.inductionOn with
  | add s t hs ht => rw [add_mul, map_add, hs, ht, map_add, map_add]
  | tmul f a =>
    induction y using TensorProduct.inductionOn with
    | add s t hs ht => rw [mul_add, map_add, hs, ht, map_add, cup_add_right]
    | tmul h b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, nerveEval_tmul, map_mul,
        Bar.Nerve.Regular.eval_cup, nerveObserve_tmul, nerveObserve_tmul, map_smul,
        cup_smul_right, smul_eq_mul, smul_eq_mul]
      ring

theorem nerveCoact_mul (f h : G.FirstCochains) :
    G.nerveRepresentation.coact (f*h) =
      G.nerveRepresentation.coact f * G.nerveRepresentation.coact h := by
  apply G.nerveEval_ext
  intro R _ _ g l
  rw [nerveEval_coact, Bar.Nerve.Regular.eval_cup, nerveEval_mul,
    nerveObserve_coact, nerveObserve_coact, cup_map]

theorem first_unit_eval (l : List (G.firstGroup.Point R)) :
    (1 : G.FirstCochains).eval l = if l = [] then 1 else 0 := by
  rw [← map_one (functions G.firstGroup), eval_functions]
  cases l with
  | nil => simp [value_nil]
  | cons x l =>
    simp only [List.cons_ne_nil, ↓reduceIte]
    exact (value_mem_iff _ _).mp Bar.one_mem_piece _ (by simp)

theorem nerveCoact_one : G.nerveRepresentation.coact 1 = 1 := by
  apply G.nerveEval_ext
  intro R _ _ g l
  change _ = G.nerveEval g l ((1 : G.FirstCochains) ⊗ₜ[K] (1 : A))
  rw [nerveEval_tmul, map_one g.eval, mul_one, nerveEval_coact, first_unit_eval, first_unit_eval]
  simp

def nerveAlgebra : G.FirstCochains →ₐ[K] G.FirstCochains ⊗[K] A where
  toFun := G.nerveRepresentation.coact
  map_one' := G.nerveCoact_one
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' := G.nerveCoact_mul
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, nerveCoact_one,
      ← Algebra.algebraMap_eq_smul_one]


end
end CharTwo.AffineGroup
