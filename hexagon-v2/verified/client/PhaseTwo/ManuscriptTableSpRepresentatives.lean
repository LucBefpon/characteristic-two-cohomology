import PhaseTwo.ManuscriptTableSpMatrix

/-! # §9, explicit involutions in the symplectic matrix group -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe v

open CharTwo.Sp4

namespace Sp

variable (K : Type) [Field K] [CharP K 2]

/-- Swap e₁ and f₁ in the ordered basis (e₁, f₁, e₂, f₂). -/
def longMatrix : Mat K :=
  ⟨!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]⟩

/-- Swap e₁ with f₂ and e₂ with f₁. -/
def shortMatrix : Mat K :=
  ⟨!![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0], by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, J_apply_alg K]
    fin_cases i <;> fin_cases j <;> simp [swap]⟩

def longPt : (group K).Point K := (points K K).symm (longMatrix K)
def shortPt : (group K).Point K := (points K K).symm (shortMatrix K)

theorem long_sq : (longPt K)^2 = 1 := by
  apply (points K K).injective
  rw [sq, map_mul, map_one, longPt, MulEquiv.apply_symm_apply]
  apply Mat.ext
  intro i j
  rw [Mat.mul_apply, Mat.coe_one, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [longMatrix]

theorem short_sq : (shortPt K)^2 = 1 := by
  apply (points K K).injective
  rw [sq, map_mul, map_one, shortPt, MulEquiv.apply_symm_apply]
  apply Mat.ext
  intro i j
  rw [Mat.mul_apply, Mat.coe_one, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [shortMatrix]

theorem longest_sq : (JPt K)^2 = 1 := by
  simpa only [sq,JPt_inv K] using inv_mul_cancel (JPt K)

variable [IsAlgClosed K]

theorem long_implements : (stdFlag K).Implements (longPt K) (concrete K).long.toLinearMap := by
  intro t
  refine ⟨![(t 0)⁻¹,t 1], ?_, fun a => ?_⟩
  · have hi : (longPt K)⁻¹ = longPt K := inv_eq_of_mul_eq_one_right (by rw [← sq,long_sq])
    apply (points K K).injective
    rw [hi,map_mul,map_mul,longPt,MulEquiv.apply_symm_apply]
    apply Mat.ext
    intro i j
    simp only [Mat.mul_apply,stdTorus_apply,diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp [longMatrix]
  · have he := (concrete K).long_coordinates ((stdData K).index_geometry (Sp4.reductive K)).1 a
    have h₀ : (concrete K).long a 0 = -a 0 := congrArg Prod.fst he
    have h₁ : (concrete K).long a 1 = a 1 := congrArg Prod.snd he
    change character ((concrete K).long a) t = _
    simp [character,Fin.prod_univ_two,h₀,h₁,zpow_neg]

theorem short_implements : (stdFlag K).Implements (shortPt K) (concrete K).short.toLinearMap := by
  intro t
  refine ⟨![(t 1)⁻¹,(t 0)⁻¹], ?_, fun a => ?_⟩
  · have hi : (shortPt K)⁻¹ = shortPt K := inv_eq_of_mul_eq_one_right (by rw [← sq,short_sq])
    apply (points K K).injective
    rw [hi,map_mul,map_mul,shortPt,MulEquiv.apply_symm_apply]
    apply Mat.ext
    intro i j
    simp only [Mat.mul_apply,stdTorus_apply,diagMat_apply]
    fin_cases i <;> fin_cases j <;> simp [shortMatrix]
  · have he := (concrete K).short_coordinates ((stdData K).index_geometry (Sp4.reductive K)).1 a
    have h₀ : (concrete K).short a 0 = -a 1 := congrArg Prod.fst he
    have h₁ : (concrete K).short a 1 = -a 0 := congrArg Prod.snd he
    change character ((concrete K).short a) t = _
    simp [character,Fin.prod_univ_two,h₀,h₁,zpow_neg]
    exact mul_comm _ _

theorem longest_implements : (stdFlag K).Implements (JPt K) w0Equiv.toLinearMap := by
  intro t
  refine ⟨t⁻¹, ?_, fun a => ?_⟩
  · apply (points K K).injective
    rw [JPt_inv,map_mul,map_mul,JPt,MulEquiv.apply_symm_apply]
    apply Mat.ext
    intro i j
    simp only [Mat.mul_apply, stdTorus_apply, diagMat_apply, JMat]
    fin_cases i <;> fin_cases j <;> simp [J, Pi.inv_apply]
  · change character (w0Equiv a) t = character a t⁻¹
    rw [w0Equiv_apply]
    simp only [character, Fin.prod_univ_two, Pi.neg_apply, Pi.inv_apply, inv_zpow, zpow_neg]

end Sp

end
end PhaseTwo.ManuscriptTable
