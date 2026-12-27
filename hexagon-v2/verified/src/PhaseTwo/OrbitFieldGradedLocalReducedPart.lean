import PhaseTwo.OrbitFieldGradedLocalReduction

/-! # Homogeneous comparison on the scalar extension of the ground reduced cone -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


def reducedPart (K : Type) [Field K] [Algebra K A] (m : Ideal A) (r : ℕ) :
    Submodule K (Reduced (Tangent m)) :=
  (piece K m r).map (Ideal.Quotient.mkₐ K (nilradical (Tangent m))).toLinearMap

theorem reducedPart_base (r : ℕ) :
    ((reducedPart K m r).baseChange L : Set _) =
      reduceInput K L (Tangent m) '' (part K L m r : Set _) := by
  have he : (reducedPart K m r).baseChange L =
      (part K L m r).map (reduceInput K L (Tangent m)).toLinearMap := by
    rw [reducedPart,part,Submodule.baseChange_eq_span,Submodule.baseChange_eq_span,
      Submodule.map_span]
    simp only [Submodule.map_coe,Set.image_image]
    rfl
  rw [he,Submodule.map_coe]
  rfl

variable {u : L ⊗[K] Tangent m →ₐ[L] L ⊗[K] Tangent n} (h : Comparison u)

def Comparison.afterReduction :
    Reduced (L ⊗[K] Reduced (Tangent m)) ≃ₐ[L] L ⊗[K] Tangent n :=
  (reduceEquiv (Scalar.Extends.original K L _)).trans h.iso

theorem Comparison.afterReduction_input (x : L ⊗[K] Tangent m) :
    h.afterReduction (Ideal.Quotient.mk _ (reduceInput K L (Tangent m) x)) = u x := by
  rw [afterReduction,AlgEquiv.trans_apply,reduceEquiv_mk,original_input,h.iso_mk]

theorem Comparison.afterReduction_image (r : ℕ) :
    h.afterReduction '' (Ideal.Quotient.mk (nilradical (L ⊗[K] Reduced (Tangent m))) ''
      ((reducedPart K m r).baseChange L : Set _)) = (part K L n r : Set _) := by
  rw [reducedPart_base,Set.image_image,Set.image_image]
  simp only [h.afterReduction_input,h.image]

variable (hr : (nilradical (Tangent m)).map (Scalar.incl K L _) =
    nilradical (L ⊗[K] Tangent m))

def Comparison.afterStable : L ⊗[K] Reduced (Tangent m) ≃ₐ[L] L ⊗[K] Tangent n :=
  (reducedChange (Scalar.Extends.original K L _) hr).trans h.iso

theorem Comparison.afterStable_input (x : L ⊗[K] Tangent m) :
    h.afterStable hr (reduceInput K L (Tangent m) x) = u x := by
  change h.iso (reduceMap (Scalar.Extends.original K L _) _) = _
  rw [original_input,h.iso_mk]

theorem Comparison.afterStable_image (r : ℕ) :
    h.afterStable hr '' ((reducedPart K m r).baseChange L : Set _) =
      (part K L n r : Set _) := by
  rw [reducedPart_base,Set.image_image]
  simp only [h.afterStable_input,h.image]

end
end PhaseTwo.OrbitFieldGradedLocal
