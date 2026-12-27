import PhaseTwo.ManuscriptEarlySpecialCoordinates
import CharTwo.SymbolSchemeLaurent
import CharTwo.VertexTorusMaximal

/-! # The determinant-one diagonal torus and its characters -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

def letter (i : I n) : Lattice n := Fin.lastCases (fun _ => -1) Torus.chartIndex i

def value (t : Fin n → Rˣ) (i : I n) : Rˣ := Fin.lastCases (∏ j, t j)⁻¹ t i

@[simp] theorem value_cast (t : Fin n → Rˣ) (i : Fin n) : value t i.castSucc = t i := by
  simp [value]

@[simp] theorem value_last (t : Fin n → Rˣ) : value t (Fin.last n) = (∏ j, t j)⁻¹ := by
  simp [value]

theorem character_letter (t : TorusPoints K n) (i : I n) : character (letter i) t = value t i := by
  cases i using Fin.lastCases with
  | last =>
    simp [letter,character]
  | cast i =>
    rw [letter,Fin.lastCases_castSucc,value_cast]
    exact Torus.chartIndex_eval t i

theorem value_product (t : Fin n → Rˣ) : (∏ i, value t i) = 1 := by
  simp [Fin.prod_univ_castSucc]

def diagonal (t : Fin n → Rˣ) : Mat n R :=
  .mk (Matrix.diagonal (fun i => (value t i).val)) (by
    rw [Matrix.det_diagonal,← Units.coe_prod,value_product,Units.val_one])

theorem diagonal_apply (t : Fin n → Rˣ) (i j : I n) :
    diagonal t i j = if i = j then (value t i).val else 0 := Matrix.diagonal_apply _ _ _

def diagonalHom (n : ℕ) (R : Type) [CommRing R] : (Fin n → Rˣ) →* Mat n R where
  toFun := diagonal
  map_one' := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [diagonal_apply]
    have he (k : I n) : value (1 : Fin n → Rˣ) k = 1 := by
      cases k using Fin.lastCases <;> simp
    rw [he,Units.val_one]
    exact Matrix.one_apply.symm
  map_mul' s t := by
    apply Subtype.ext
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (value (s*t) i).val = (value s i).val * (value t i).val
    rw [← Units.val_mul]
    congr 1
    cases i using Fin.lastCases <;> simp [Finset.prod_mul_distrib,mul_comm]

end
end PhaseTwo.Manuscript.Special
