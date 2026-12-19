import CharTwo.BarNerveFirst
import CharTwo.TangentPoints

/-!
# Infinitesimal arguments of a regular cochain
A vector with test-algebra coefficients, scaled by a square-zero
parameter, gives a genuine point of the first kernel.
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

open MvPolynomial
abbrev SquareParam (R : Type) [CommRing R] := {t : R // t^2 = 0}

namespace SquareParam

def extend (u : R →ₐ[K] S) (t : SquareParam R) : SquareParam S :=
  ⟨u t.val, by rw [← map_pow, t.prop, map_zero]⟩

def plus (K : Type) [Field K] [CharP K 2] [Algebra K R] (t s : SquareParam R) :
    SquareParam R := ⟨t.val + s.val, by rw [add_sq K, t.prop, s.prop, zero_add]⟩

end SquareParam

/-- The point with coordinate action a ↦ ε(a) + t X(a) for the
tangent vector X classified by p. -/
def infinitesimal (p : G.Q →ₐ[K] R) (t : SquareParam R) : G.Point R :=
  ⟨{
    toFun a := algebraMap K R (G.ε a) + t.val * G.vector p a
    map_zero' := by simp
    map_one' := by simp [vector_apply, linearJet_one]
    map_add' a b := by simp only [map_add, mul_add]; ring
    map_mul' a b := by
      rw [map_mul, map_mul, G.vector_derives p a b, Point.one_eval, Point.one_eval]
      have h : t.val * G.vector p a * (t.val * G.vector p b) = 0 := by
        rw [mul_mul_mul_comm, ← sq, t.prop, zero_mul]
      rw [add_mul, mul_add, mul_add, mul_add, h]
      ring
    commutes' c := by
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply, vector_apply, linearJet_scalar,
        map_zero, mul_zero, add_zero] }⟩

theorem infinitesimal_eval (p : G.Q →ₐ[K] R) (t : SquareParam R) (a : A) :
    (G.infinitesimal p t).eval a = algebraMap K R (G.ε a) + t.val * p (G.linearJet a) := rfl

theorem infinitesimal_first (p : G.Q →ₐ[K] R) (t : SquareParam R) :
    G.InFirst (G.infinitesimal p t) := by
  intro a
  rw [infinitesimal_eval, add_sq K, mul_pow, t.prop, zero_mul, add_zero]

def nerveTangent (p : G.Q →ₐ[K] R) (t : SquareParam R) : G.firstGroup.Point R :=
  ⟨(G.firstPoints R).symm ⟨_, G.infinitesimal_first p t⟩⟩

theorem nerveTangent_inclusion (p : G.Q →ₐ[K] R) (t : SquareParam R) :
    G.firstInclusion.point (G.nerveTangent p t) = G.infinitesimal p t := rfl

theorem nerveTangent_π (p : G.Q →ₐ[K] R) (t : SquareParam R) (a : A) :
    (G.nerveTangent p t).eval (G.π a) =
      algebraMap K R (G.ε a) + t.val * p (G.linearJet a) := rfl

theorem nerveTangent_natural (p : G.Q →ₐ[K] R) (t : SquareParam R) (u : R →ₐ[K] S) :
    Point.extend u (G.nerveTangent p t) =
      G.nerveTangent (u.comp p) (SquareParam.extend u t) := by
  apply Point.ext
  apply AlgHom.ext
  intro a
  obtain ⟨a,rfl⟩ := G.π_surjective a
  rw [Point.extend_eval, nerveTangent_π, nerveTangent_π, map_add, map_mul, u.commutes]
  rfl

theorem nerveTangent_expand (p : G.Q →ₐ[K] R) (t : SquareParam R) (a : G.First) :
    (G.nerveTangent p t).eval a - algebraMap K R (G.firstGroup.ε a) =
      ∑ i, (t.val * p (X i)) * algebraMap K R ((G.model.v i).val.lin a) := by
  obtain ⟨a,rfl⟩ := G.π_surjective a
  rw [nerveTangent_π, firstGroup_ε, add_sub_cancel_left, G.linearJet_expand, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, AlgHom.commutes, ← mul_assoc]
  exact congrArg (fun c => (t.val * p (X i)) * algebraMap K R c) (G.generator_π _ _).symm

/-- The diagonal polynomial is the multilinear coefficient of the
regular cochain at first-kernel points with independent infinitesimals. -/
theorem nerveTangent_diagonal (p : G.Q →ₐ[K] R) (l : List (SquareParam R))
    {f : Bar.Cochain K G.Aug} (hf : f ∈ Bar.piece K G.Aug l.length) :
    (realizeBar G.firstGroup f).eval (l.map (G.nerveTangent p)) =
      (l.map Subtype.val).prod * p (Bar.diagonal G.model.v f) := by
  induction l generalizing f with
  | nil =>
    rw [List.map_nil, eval_realize_nil, List.map_nil, List.prod_nil, one_mul]
    have h : Bar.diagonal G.model.v f = algebraMap K G.Q (f []) :=
      (congrArg (Bar.diagonal G.model.v) (Bar.of_mem_piece_zero hf)).trans
        (AlgHom.commutes _ _)
    rw [h, AlgHom.commutes]
  | cons t l ih =>
    rw [List.map_cons, eval_realize_split _ G.model.v _ (G.nerveTangent_expand p t),
      List.map_cons, List.prod_cons, Bar.diagonal_rec,
      Bar.mem_piece.mp hf [] (by simp), map_zero, zero_add, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (Bar.shift_mem hf _), map_mul]
    ring


end
end CharTwo.AffineGroup
