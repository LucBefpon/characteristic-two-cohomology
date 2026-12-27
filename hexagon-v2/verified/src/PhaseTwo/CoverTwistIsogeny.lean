import PhaseTwo.CoverTwistMaps
import PhaseTwo.ClausesCentral

/-! # Finite faithfully flat central morphisms under scalar conjugation -/

namespace PhaseTwo.CoverTwist
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]


/-- A commutative square with horizontal ring isomorphisms is a base
change square. Here the vertical arrows are the algebra structures. -/
def baseEquiv [Algebra A B] [Algebra D C] (t : A ≃+* D) (u : B ≃+* C)
    (h : ∀ a, algebraMap D C (t a) = u (algebraMap A B a)) :
    letI : Algebra A D := t.toRingHom.toAlgebra
    (D ⊗[A] B) ≃ₐ[D] C := by
  letI : Algebra A D := t.toRingHom.toAlgebra
  let t' : D ≃ₐ[A] A := AlgEquiv.ofRingEquiv (f := t.symm) (fun a => t.symm_apply_apply a)
  let f := Algebra.TensorProduct.congr t' (AlgEquiv.refl : B ≃ₐ[A] B)
  let g := Algebra.TensorProduct.lid A B
  refine AlgEquiv.ofRingEquiv (f := (f.trans g).toRingEquiv.trans u) ?_
  intro d
  obtain ⟨a,rfl⟩ := t.surjective d
  change u (g (f (t a ⊗ₜ[A] (1 : B)))) = algebraMap D C (t a)
  rw [h]
  change u (g (t.symm (t a) ⊗ₜ[A] (1 : B))) = _
  rw [RingEquiv.symm_apply_apply,show g = Algebra.TensorProduct.lid A B from rfl,
    Algebra.TensorProduct.lid_tmul,Algebra.smul_def,mul_one]

variable [Algebra L A] [Algebra L B] [Algebra L C] [Algebra L D]
    {σ : L ≃ₐ[K] L} {X : AffineGroup L A} {Y : AffineGroup L B}
    {Z : AffineGroup L C} {W : AffineGroup L D}

theorem Transport.isogeny (u : Transport σ Y Z) (t : Transport σ X W)
    {π : Y.Hom X} (hπ : CentralIsogeny π) : CentralIsogeny (u.map t π) := by
  let : Algebra A B := π.pull.toRingHom.toAlgebra
  let : Algebra D C := (u.map t π).pull.toRingHom.toAlgebra
  let : Algebra A D := t.ring.toRingHom.toAlgebra
  let e : (D ⊗[A] B) ≃ₐ[D] C := baseEquiv t.ring u.ring (u.map_pull t π)
  refine ⟨?_,?_,u.central t π hπ⟩
  · let : Module.Finite A B := hπ.finite
    let := Module.Finite.base_change A D B
    exact Module.Finite.equiv e.toLinearEquiv
  exact Clauses.faithfulOfEquiv e (Clauses.faithfulBaseChange D hπ.faithful)


end
end PhaseTwo.CoverTwist
