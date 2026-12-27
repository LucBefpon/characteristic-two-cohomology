import PhaseTwo.GaloisBlockPiece
import PhaseTwo.GaloisBlockAddition
import PhaseTwo.GaloisCommutantField

/-! # A single summand over its field of definition -/

namespace PhaseTwo.GaloisBlock
noncomputable section
open CharTwo
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K E R I : Type} [Field K] [Field E] [Algebra K E] [CommRing R] [Algebra K R]

namespace System
variable (s : System K E R I)
open GaloisAction


/-- The stabilizer-fixed part of the geometric label summand.
The scalar ring is the intermediate field fixed by that stabilizer. -/
def fixedSpace (i : I) : Submodule (s.field i) (E ⊗[K] R) where
  carrier := {x | s.pr i x = x ∧ ∀ σ, s.move σ i = i → permute σ x = x}
  zero_mem' := ⟨map_zero _,fun _ _ => map_zero _⟩
  add_mem' hx hy := ⟨(map_add _ _ _).trans (congrArg₂ (· + ·) hx.1 hy.1),
    fun σ he => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.2 σ he) (hy.2 σ he))⟩
  smul_mem' c x hx := by
    change s.pr i (c.val • x) = c.val • x ∧ ∀ σ, s.move σ i = i →
      permute σ (c.val • x) = c.val • x
    refine ⟨by rw [map_smul,hx.1],fun σ he => ?_⟩
    rw [permute_smul,hx.2 σ he,s.mem_field.mp c.property σ he]

theorem mem_fixedSpace (i : I) (x : E ⊗[K] R) :
    x ∈ s.fixedSpace i ↔ s.pr i x = x ∧ ∀ σ, s.move σ i = i → permute σ x = x := Iff.rfl

theorem fixedSpace_range (i : I) (x : s.fixedSpace i) : x.val ∈ LinearMap.range (s.pr i) :=
  ⟨x.val,x.property.1⟩

theorem move_ground (i : I) (σ : E ≃ₐ[K] E) (x : R) :
    permute σ (s.pr i ((1:E) ⊗ₜ[K] x)) = s.pr (s.move σ i) ((1:E) ⊗ₜ[K] x) := by
  rw [← s.move_pr,permute_tmul,map_one]

theorem read_mem (i : I) (x : R) : s.pr i ((1:E) ⊗ₜ[K] x) ∈ s.fixedSpace i :=
  ⟨s.pr_square _ _,fun σ he => by rw [s.move_ground,he]⟩

def readFixed (i : I) : R →ₗ[K] s.fixedSpace i where
  toFun x := ⟨_,s.read_mem i x⟩
  map_add' x y := Subtype.ext (by
    change s.pr i ((1:E) ⊗ₜ[K] (x+y)) = s.pr i ((1:E) ⊗ₜ[K] x) + s.pr i ((1:E) ⊗ₜ[K] y)
    rw [TensorProduct.tmul_add,map_add])
  map_smul' c x := Subtype.ext (by
    change s.pr i ((1:E) ⊗ₜ[K] (c • x)) = c • s.pr i ((1:E) ⊗ₜ[K] x)
    rw [TensorProduct.tmul_smul]
    exact ((s.pr i).restrictScalars K).map_smul c _)

theorem readFixed_apply (i : I) (x : R) :
    (s.readFixed i x).val = s.pr i ((1:E) ⊗ₜ[K] x) := rfl

end System
end
end PhaseTwo.GaloisBlock
