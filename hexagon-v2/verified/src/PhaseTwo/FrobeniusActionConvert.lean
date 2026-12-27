import PhaseTwo.FrobeniusActionFiltration
import PhaseTwo.FrobeniusActionHalf
import CharTwo.UntwistCoaction

/-! # Associated graded algebras and change of scalars by Frobenius -/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
open HeightField HeightGraded

def untwistFiltration (J : Increasing K R) : Increasing K (Untwist K R) where
  space m := Untwist.sub (J.space m)
  one := J.one
  mul hx hy := J.mul hx hy
  mono _ _ h _ hx := J.mono h hx
  exhaustive x := J.exhaustive (Untwist.val x)

variable (J : Increasing K R)

/-- The inverse twist commutes with the quotient by the shift in the Rees algebra. -/
def convert : Untwist K J.Gr ≃ₐ[K] (untwistFiltration J).Gr where
  __ := (Untwist.of K J.Gr).symm
  commutes' _ := rfl

theorem convert_term (m : ℤ) (x : J.space m) :
    convert J (Untwist.of K J.Gr (J.term m x)) =
      (untwistFiltration J).term m ⟨Untwist.of K R x.val,x.property⟩ := rfl

variable {J} {P : Increasing K (Untwist K R)}
  (h : ∀ m, P.space m = Untwist.sub (J.space m))

include h in
theorem convert_mem {m : ℤ} (x : J.space m) : Untwist.of K R x.val ∈ P.space m := by
  rw [h]
  exact x.property

include h in
theorem untwist_eq : P = untwistFiltration J := increasing_ext h

def grEquiv : Untwist K J.Gr ≃ₐ[K] P.Gr := by
  have q := untwist_eq h
  subst P
  exact convert J

theorem grEquiv_term (m : ℤ) (x : J.space m) :
    grEquiv h (Untwist.of K J.Gr (J.term m x)) =
      P.term m ⟨Untwist.of K R x.val,convert_mem h x⟩ := by
  have q := untwist_eq h
  subst P
  exact convert_term J m x

end PhaseTwo.FrobeniusAction
