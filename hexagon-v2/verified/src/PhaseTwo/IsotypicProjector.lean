import PhaseTwo.IsotypicCenter

/-! # The isotypic projectors satisfy the scalar criterion on the center -/

namespace PhaseTwo.Isotypic
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 590000
variable {E B N I : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup N] [Module E N]
    {J : AffineGroup E B} {W : J.Representation N}
variable {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)] {n : I → ℕ}
namespace Rows
variable (r : Rows W I U n)

theorem row_idem (i : I) : (r.row i).comp (r.row i) = r.row i := by
  apply LinearMap.ext
  intro x
  apply r.ext
  intro j k
  rw [LinearMap.comp_apply]
  by_cases h : j = i
  · subst j
    rw [r.read_row]
  rw [r.read_away h,r.read_away h]

theorem row_orth {i j : I} (h : i ≠ j) : (r.row i).comp (r.row j) = 0 := by
  apply LinearMap.ext
  intro x
  apply r.ext
  intro l k
  rw [LinearMap.comp_apply,LinearMap.zero_apply,map_zero]
  by_cases hl : l = i
  · subst l
    rw [r.read_row,r.read_away h]
  rw [r.read_away hl]

theorem row_nonzero (i : I) : r.row i ≠ 0 := by
  have := r.nontrivial i
  obtain ⟨u,hu⟩ := exists_ne (0 : U i)
  let k : Fin (n i) := ⟨0,r.positive i⟩
  intro hz
  have he := r.read_row i k (r.put i k u)
  rw [r.read_put,hz,LinearMap.zero_apply,map_zero] at he
  exact hu he.symm

theorem row_separate {x y : N} (h : ∀ i, r.row i x = r.row i y) : x = y := by
  apply r.ext
  intro i k
  rw [← r.read_row i k x,h,r.read_row]

theorem row_rational (i : I) : W.Intertwines W (r.row i) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  apply r.ext
  intro j k
  rw [r.read_action]
  by_cases h : j = i
  · subst j
    rw [r.read_row,r.read_row,r.read_action]
  rw [r.read_away h,r.read_away h,map_zero]

theorem row_eq_zero (i : I) (x : N) : r.row i x = 0 ↔ ∀ k, r.e x i k = 0 := by
  constructor
  · intro he k
    rw [← r.read_apply,← r.read_row i k x,he,map_zero]
  intro he
  apply r.ext
  intro j k
  rw [map_zero]
  by_cases h : j = i
  · subst j
    rw [r.read_row,r.read_apply,he]
  rw [r.read_away h]

def columns [Fintype I] : Columns W I where
  p := r.row
  idem := r.row_idem
  orth := r.row_orth
  nonzero := r.row_nonzero
  separate := r.row_separate
  rational := r.row_rational
  central := r.row_central
  scalar := r.row_scalar

end Rows
end
end PhaseTwo.Isotypic
