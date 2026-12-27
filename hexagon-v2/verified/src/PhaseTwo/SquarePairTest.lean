import PhaseTwo.SquarePair

/-! # The infinitesimal-invariant correspondence as a functor of points -/
namespace PhaseTwo.SquarePair
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
variable {R : Type} [CommRing R] [Algebra K R]

/-- Equality on the common quotient, meaningful on nonreduced test rings as well. -/
def Paired (red : G.Reductive) (x : G.Cone →ₐ[K] R) (y : G.Involutions →ₐ[K] R) : Prop :=
  ∀ a, x (onCone red a) = y (onGroup red a)

variable {red} {x : G.Cone →ₐ[K] R} {y : G.Involutions →ₐ[K] R}

theorem Paired.map {S : Type} [CommRing S] [Algebra K S] (h : Paired red x y) (u : R →ₐ[K] S) :
    Paired red (u.comp x) (u.comp y) :=
  fun a => congrArg u (h a)

theorem Paired.forward_eq (h : Paired red x y) (b : G.Involutions) :
    x (forward red b) = y b ^ 2 := by
  rw [forward_apply,h,group_lift,map_pow]

theorem Paired.backward_eq (h : Paired red x y) (a : G.Cone) :
    y (backward red a) = x a ^ 2 := by
  rw [backward_apply,← h,cone_lift,map_pow]

variable [IsReduced R]

theorem sq_injective (K : Type) [Field K] [CharP K 2] [Algebra K R] {a b : R}
    (h : a^2 = b^2) : a = b := by
  nontriviality R
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  exact frobenius_inj R 2 h

theorem paired_iff_forward :
    Paired red x y ↔ ∀ b, x (forward red b) = y b ^ 2 := by
  refine ⟨Paired.forward_eq,fun h a => sq_injective K ?_⟩
  rw [← h,forward_group,map_pow]

theorem paired_iff_backward :
    Paired red x y ↔ ∀ a, y (backward red a) = x a ^ 2 := by
  refine ⟨Paired.backward_eq,fun h a => sq_injective K ?_⟩
  rw [← h,backward_cone,map_pow]

theorem Paired.right {z : G.Involutions →ₐ[K] R} (h : Paired red x y) (h' : Paired red x z) :
    y = z :=
  AlgHom.ext fun b => sq_injective K ((h.forward_eq b).symm.trans (h'.forward_eq b))

theorem Paired.left {z : G.Cone →ₐ[K] R} (h : Paired red x y) (h' : Paired red z y) :
    x = z :=
  AlgHom.ext fun a => sq_injective K ((h.backward_eq a).symm.trans (h'.backward_eq a))

end
end PhaseTwo.SquarePair
