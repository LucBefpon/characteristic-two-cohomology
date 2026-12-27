import ProjBridgeAlgebra
import Char2AtlasBundleSections

/-! Explicit bridge from the full global matching families, on U ∩ Uᵢ
with U the whole space, to the atlas powers and their rational coefficients. -/
noncomputable section
namespace ProjBridge
open TopologicalSpace Char2Atlas
set_option autoImplicit false

variable {K E Y ι : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} (D : LineBundleCover P.stalks ι)

def matchingEquiv (n : ℕ) : Global D n ≃ₗ[K] D.matching n where
  toFun s := ⟨fun i => restrict (le_inf le_top le_rfl) (s.val i),
    fun i j y hi hj => s.property i j y trivial hi hj⟩
  invFun s := ⟨fun i => restrict inf_le_right (s.val i),
    fun i j y _ hi hj => s.property i j y hi hj⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matching_mul {n m : ℕ} (s : Global D n) (t : Global D m) (i : ι) :
    (matchingEquiv D (n+m) (Power.mul s t)).val i =
      (matchingEquiv D n s).val i * (matchingEquiv D m t).val i := rfl

namespace Presentation
variable [PreirreducibleSpace Y] {D} {M : CartierData P.stalks} {r : ι → E}
    (h : D.Presentation M r) (y : Y) {n m : ℕ}

def coeff (n : ℕ) : Global D n ≃ₗ[K] M.piece n :=
  (matchingEquiv D n).trans (h.equivalence n y).symm

theorem local_value (s : Global D n) (i : ι) (x : Y) (hx : x ∈ D.U i) :
    r i ^ n * (coeff h y n s).val = (s.val i).val ⟨x,trivial,hx⟩ := by
  have he : h.equivalence n y (coeff h y n s) = matchingEquiv D n s :=
    (h.equivalence n y).apply_symm_apply _
  exact congrArg (fun u : D.matching n => (u.val i).val ⟨x,hx⟩) he

theorem coeff_mul (s : Global D n) (t : Global D m) :
    (coeff h y (n+m) (Power.mul s t)).val = (coeff h y n s).val * (coeff h y m t).val := by
  obtain ⟨i, hi⟩ := D.cover y
  apply mul_left_cancel₀ (pow_ne_zero (n+m) (h.frame i).nz)
  rw [local_value h y _ i y hi, pow_add, mul_mul_mul_comm, local_value h y _ i y hi,
    local_value h y _ i y hi]
  rfl

theorem coeff_unit : (coeff h y 0 (Power.unit D ⊤)).val = 1 := by
  obtain ⟨i, hi⟩ := D.cover y
  have he := local_value h y (Power.unit D ⊤) i y hi
  rw [pow_zero, one_mul] at he
  exact he

end Presentation
end ProjBridge
end
