import PhaseTwo.OrbitFieldGradedLocalReducedPart
import PhaseTwo.OrbitFieldGradedLocalMarks

/-! # Stability tests and the obstruction to separable definition -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open HeightField
variable {E : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

theorem incl_comp_up :
    (up K E L A).comp (Scalar.incl K E A) = Scalar.incl K L A :=
  RingHom.ext (fun x => up_one x)

omit [Algebra E L] [IsScalarTower K E L] in
theorem nil_closed [Algebra.IsAlgebraic K E] [IsAlgClosed L]
    (hs : NilStable K E A)
    (he : (nilradical A).map (Scalar.incl K E A) = nilradical (E ⊗[K] A)) :
    (nilradical A).map (Scalar.incl K L A) = nilradical (L ⊗[K] A) := by
  let j : E →ₐ[K] L := IsAlgClosed.lift
  let : Algebra E L := j.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have ht := hs L
  rw [← he,Ideal.map_map,incl_comp_up] at ht
  exact ht

omit [Algebra E L] [IsScalarTower K E L] in
theorem nil_arbitrary [Algebra.IsAlgebraic K E]
    (hs : NilStable K E A)
    (he : (nilradical A).map (Scalar.incl K E A) = nilradical (E ⊗[K] A)) :
    (nilradical A).map (Scalar.incl K L A) = nilradical (L ⊗[K] A) := by
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  refine le_antisymm (nil_map_le _) ?_
  intro x hx
  apply (up_extends (L := M)).map_mem_iff.mp
  rw [Ideal.map_map,incl_comp_up,nil_closed hs he]
  exact mem_nilradical.mpr ((mem_nilradical.mp hx).map _)

variable {u : E ⊗[K] Tangent m →ₐ[E] E ⊗[K] Tangent n}
    {v : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n}

theorem Comparison.nil_map (h : Comparison u) (g : Comparison v)
    (he : ∀ x, v (up K E L _ x) = up K E L _ (u x)) :
    (nilradical (E ⊗[K] Tangent m)).map (up K E L _) = nilradical (L ⊗[K] Tangent m) := by
  rw [h.radical,g.radical]
  exact OrbitField.kernel_map up_extends up_extends u v he

theorem Comparison.nil_stable [CharP K 2] (h : Comparison u)
    (hr : ∀ (M : Type) [Field M] [Algebra K M], IsReduced (M ⊗[K] Tangent n)) :
    NilStable K E (Tangent m) := by
  intro M _ _ _ _
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  exact h.nil_map (h.ascend (extend_up u) (hr M)) (extend_up u)

theorem NilStable.geometric (h : NilStable K E A)
    (hd : ∀ (M : Type) [Field M] [Algebra K M], (nilradical (M ⊗[K] A)).IsPrime)
    (P : Type) [Field P] [Algebra E P] :
    IsDomain (P ⊗[E] Reduced (E ⊗[K] A)) := by
  let := Algebra.compHom P (algebraMap K E)
  let := IsScalarTower.of_compHom K E P
  let e := reducedChange up_extends (h P)
  have := hd P
  have : IsDomain (Reduced (P ⊗[K] A)) := Ideal.Quotient.isDomain _
  exact e.injective.isDomain e

end
end PhaseTwo.OrbitFieldGradedLocal
