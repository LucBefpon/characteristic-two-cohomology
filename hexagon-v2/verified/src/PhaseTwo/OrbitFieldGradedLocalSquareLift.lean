import PhaseTwo.OrbitFieldGradedLocalSquareTest

/-! # Recovering a geometric algebra map from a ground isomorphism on relative squares -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


def squareHom (K A : Type) [Field K] [CharP K 2] [CommRing A] [Algebra K A] :
    A →+* squares K A where
  toFun := sqElt K
  map_one' := Subtype.ext (one_pow 2)
  map_zero' := Subtype.ext (zero_pow (by decide : (2:ℕ) ≠ 0))
  map_add' x y := Subtype.ext (AffineGroup.add_sq K x y)
  map_mul' x y := Subtype.ext (mul_pow x y 2)

variable [CharP K 2]

theorem lift_squares [IsAlgClosed K] [IsReduced B] (e : squares K A ≃ₐ[K] squares K B) :
    ∃ g : A →ₐ[K] B, Function.Surjective g ∧ (∀ x, g x = 0 → x^2 = 0) ∧
      ∀ x, e (sqElt K x) = sqElt K (g x) := by
  let f := ((squares K B).val.comp e.toAlgHom).toRingHom.comp (squareHom K A)
  have hc (c : K) : f (algebraMap K A c) = algebraMap K B c ^ 2 := by
    have h : sqElt K (algebraMap K A c) = algebraMap K (squares K A) (c^2) :=
      Subtype.ext (map_pow (algebraMap K A) c 2).symm
    change (e (sqElt K (algebraMap K A c))).val = _
    rw [h,e.commutes,← map_pow]
    rfl
  obtain ⟨g,hg,_⟩ := SquarePair.root_hom f hc
    (fun x => squares_root (fun c => IsAlgClosed.exists_pow_nat_eq c (by decide))
      (e (sqElt K x)).property)
  refine ⟨g,?_,?_,fun x => Subtype.ext (hg x)⟩
  · intro y
    obtain ⟨x,hx⟩ := squares_root (fun c => IsAlgClosed.exists_pow_nat_eq c (by decide))
      (e.symm (sqElt K y)).property
    have ht : sqElt K x = e.symm (sqElt K y) := Subtype.ext hx
    refine ⟨x,SquarePair.sq_injective K ?_⟩
    rw [← hg]
    change (e (sqElt K x)).val = _
    rw [ht,e.apply_symm_apply]
    rfl
  intro x hx
  have ht : e (sqElt K x) = e 0 := by
    rw [map_zero]
    exact Subtype.ext ((hg x).trans (by rw [hx,zero_pow (by decide : (2:ℕ) ≠ 0)]; rfl))
  exact congrArg Subtype.val (e.injective ht)

def squareRise (L : Type) [Field L] [Algebra K L] (e : squares K A ≃ₐ[K] squares K B) :
    squares L (L ⊗[K] A) ≃ₐ[L] squares L (L ⊗[K] B) :=
  (square_extends (K := K) (L := L) (A := A)).equiv.symm.trans
    ((scaleIso L e).trans square_extends.equiv)

theorem squareRise_apply (e : squares K A ≃ₐ[K] squares K B) (x : squares K A) :
    squareRise L e (squareIncl K L A x) = squareIncl K L B (e x) := by
  let w := square_extends (K := K) (L := L) (A := A)
  rw [squareRise,AlgEquiv.trans_apply,← w.equiv_one,w.equiv.symm_apply_apply,
    AlgEquiv.trans_apply,scaleIso_tmul,Scalar.Extends.equiv_one]

theorem squareRise_on [CharP L 2] [IsAlgClosed L] [IsReduced (L ⊗[K] B)]
    (e : squares K A ≃ₐ[K] squares K B) :
    ∃ g : L ⊗[K] A →ₐ[L] L ⊗[K] B, Function.Surjective g ∧
      (∀ x, g x = 0 → x^2 = 0) ∧
      (∀ x, squareIncl K L B (e x) = squareMap g (squareIncl K L A x)) := by
  obtain ⟨g,hs,hk,hg⟩ := lift_squares (squareRise L e)
  refine ⟨g,hs,hk,fun x => ?_⟩
  obtain ⟨z,hz⟩ := squares_root (fun c => IsAlgClosed.exists_pow_nat_eq c (by decide))
    (squareIncl K L A x).property
  have he : sqElt L z = squareIncl K L A x := Subtype.ext hz
  rw [← squareRise_apply,← he,hg,squareMap_sq]

end
end PhaseTwo.OrbitFieldGradedLocal
