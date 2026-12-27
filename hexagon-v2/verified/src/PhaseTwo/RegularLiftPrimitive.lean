import PhaseTwo.RegularLiftDefect
import PhaseTwo.RegularLiftCoordinates

/-!
# Splitting central errors with coefficients in a test ring

Expand the finitely many coefficient directions of a regular cocycle
in a basis of its value span. Scalar cocycles have scalar primitives.
Recombine to obtain a primitive in the original ideal, even when that
ideal is infinite-dimensional and carries two different scalar maps.
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

def Splits (X : AffineGroup E A) : Prop :=
  ∀ c : X.Point E → X.Point E → E,
    (∃ z : A ⊗[E] A, ∀ x y : X.Point E, c x y = productMap x.eval y.eval z) →
    (∀ x y z, c x y + c (x*y) z = c x (y*z) + c y z) →
    ∃ a : A, ∀ x y : X.Point E, c x y = x.eval a + y.eval a - (x*y).eval a

def coboundary (L : Type) [Field L] [Algebra L R] {P : Type} [Group P] :
    (P → R) →ₗ[L] (P × P → R) where
  toFun a s := a s.1 + a s.2 - a (s.1*s.2)
  map_add' a b := by funext s; simp only [Pi.add_apply]; ring
  map_smul' c a := by
    funext s
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sub,smul_add]

theorem coboundary_apply {P : Type} [Group P] (a : P → R) (x y : P) :
    coboundary L a (x,y) = a x + a y - a (x*y) := rfl

variable {p : R →ₐ[L] S} {c : X.Point E × X.Point E → R}

theorem Splits.primitive (h : Splits X) (hc : c ∈ smallValues (pairs X) i p) (he : Cocycle c) :
    ∃ a ∈ smallValues (points X) i p, coboundary L a = c := by
  let := i.toAlgebra
  obtain ⟨n,r,u,hr,hc'⟩ := decompose (v := pairs X) hc.1 hc.2
  have hl (j : Fin n) : ∃ b : A, ∀ x y : X.Point E,
      u j (c (x,y)) = x.eval b + y.eval b - (x*y).eval b := by
    obtain ⟨z,hz⟩ := scalar_coordinates (v := pairs X) hc.1 (u j)
    refine h (fun x y => u j (c (x,y))) ⟨z,fun x y => (hz (x,y)).symm⟩ ?_
    intro x y z
    rw [← map_add,← map_add,he]
  choose b hb using hl
  let w (j : Fin n) (x : X.Point E) := x.eval (b j) • r j
  have hw (j) : w j ∈ smallValues (points X) i p := by
    refine ⟨?_,fun x => ?_⟩
    · have eq : w j = (fun x : X.Point E => i (x.eval (b j))) * (fun _ => r j) :=
        funext fun _ => Algebra.smul_def _ _
      rw [eq]
      exact Subalgebra.mul_mem _ (value (points X) i (b j)) (constant _ _ _)
    rw [show w j x = i (x.eval (b j)) * r j from Algebra.smul_def _ _]
    exact Ideal.mul_mem_left _ _ (hr j)
  refine ⟨∑ j, w j,Submodule.sum_mem _ (fun j _ => hw j),?_⟩
  rw [map_sum]
  funext s
  obtain ⟨x,y⟩ := s
  rw [Finset.sum_apply,← hc' (x,y)]
  apply Finset.sum_congr rfl
  intro j _
  rw [coboundary_apply,hb,sub_smul,add_smul]

end
end PhaseTwo.RegularLift
