import PhaseTwo.OrbitFieldClosures

/-! # Ground-field singularities, dimension and the two restriction maps -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {D : Type} [CommRing D] [Algebra L D] {Z : (G.extendField L).AlgebraAction D}
    {I : Ideal B} {π : C →ₐ[L] D}
open Presentation
universe u
variable [CharP K 2] [Algebra.FiniteType K A] [CharP L 2]

structure Result (X : G.AlgebraAction B) (I : Ideal B)
    (V : G.AlgebraAction (B ⧸ I)) (n : ℕ) : Prop where
  equivariant : X.Equivariant V (restriction K I)
  prime : I.IsPrime
  finite : Algebra.FiniteType K (B ⧸ I)
  dimension : ringKrullDim (B ⧸ I) = ↑n
  lie : V.firstInvariants = V.lieInvariants
  first : X.firstInvariants.map (restriction K I) = V.firstInvariants
  actual : X.lieInvariants.map (restriction K I) = V.lieInvariants
  regular : Regular.{u} K V.firstInvariants n
  lie_regular : Regular.{u} K V.lieInvariants n

theorem Presentation.result (w : Presentation X Y j I Z π)
    [Algebra.FiniteType K B] {n : ℕ} (hp : I.IsPrime)
    (hs : Y.lieInvariants.map π = Z.lieInvariants)
    (r : Orbit.RegularRing.{0} L Z.firstInvariants n) (hd : ringKrullDim D = ↑n) :
    Result.{u} X I w.action n := by
  obtain ⟨a,b⟩ := w.regular.{u} r
  have h := w.lie hs
  refine ⟨w.equivariant,hp,inferInstance,(Krull w.scalar_quotient).trans hd,
    w.action.first_eq_lie,?_,h,a,b⟩
  rw [X.first_eq_lie,w.action.first_eq_lie,h]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem Result.onto {V : G.AlgebraAction (B ⧸ I)} {n : ℕ} (h : Result.{u} X I V n)
    (a : V.firstInvariants) : ∃ b : X.firstInvariants, restriction K I b.val = a.val := by
  have ha := h.first.ge a.property
  obtain ⟨b,hb,e⟩ := ha
  exact ⟨⟨b,hb⟩,e⟩

end
end PhaseTwo.OrbitField
