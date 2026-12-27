import PhaseTwo.ManuscriptEarlyKoszulExamples
import CharTwo.ExampleSL3Roots
import CharTwo.ExampleG2SL4SL4Roots

/-! # The matrix realizations of the two special linear examples -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

open CharTwo.Extension.FaceCartan

variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

def sl3Coordinates : Coordinates (SL3.stdData K) ∅ Unit where
  code :=
    { toFun := fun i _ => ((SL3.stdIndex K).symm (faceToΛ _ ∅ i) : ℤ)
      map_zero' := by ext;simp
      map_add' := by intro i j;ext;simp }
  inj := by
    intro x y h
    apply faceToΛ_injective _ _
    apply (SL3.stdIndex K).symm.injective
    exact Int.ofNat_injective (congrFun h ())
  pos := fun _ _ => Int.natCast_nonneg _
  surj := by
    intro a ha
    let x := SL3.stdIndex K (a ()).toNat
    refine ⟨⟨x.val,x.property,by simp⟩,?_⟩
    ext i
    change ((SL3.stdIndex K).symm (SL3.stdIndex K (a ()).toNat) : ℤ) = _
    rw [AddEquiv.symm_apply_apply,Int.toNat_of_nonneg (ha ())]

theorem matrix_sl3 : HalvedKoszul (SL3.group K) := by
  refine halved_of_coordinates (SL3.reductive K) (sl3Coordinates K) ?_
  intro a ha
  obtain ⟨x,rfl⟩ := (sl3Coordinates K).surj _ ha
  rw [Coordinates.deg_code]
  let j := faceToΛ (SL3.stdData K) ∅ x
  let k := (SL3.stdIndex K).symm j
  have h : x.val = k • (SL3.ω₁ + SL3.ω₂) :=
    congrArg (fun u : (SL3.stdData K).Λ => u.val) ((SL3.stdIndex K).apply_symm_apply j).symm
  rw [h,SL3.stdData_degree_multiple]
  change 2 * (k : ℤ) = 2 * ∑ _ : Unit, (k : ℤ)
  simp

theorem matrix_sl4 : HalvedKoszul (G2SL4.SL4.group K) :=
  sl4 (G2SL4.SL4.reductive K) (G2SL4.SL4.stdData_hasType K)
    (G2SL4.SL4.stdData_simplyConnected K)

end
end PhaseTwo.Manuscript.Koszul
