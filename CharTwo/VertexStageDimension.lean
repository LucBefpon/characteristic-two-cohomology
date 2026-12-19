import CharTwo.VertexStageFinite
import CharTwo.VertexStageLength
import CharTwo.VertexDirectOrdinaryMaps

/-!
# Every ordinary Ext stage and its graded pieces are finite dimensional

The Ext classes from R / m^k are themselves killed by m^k, already on
the actual Hom complex.
-/
namespace CharTwo.Canonical.Stage
noncomputable section
open Direct
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {U : IndexedAlgebra K R ℤ}
    (L : Internal U) {m n : ℕ}

theorem killed_all (a : R) (ha : a ∈ (irrelevant U)^m) (x : All U m n) : a • x = 0 := by
  obtain ⟨z,rfl⟩ := (extBoundaries K R (Source U m) n).mkQ_surjective x
  rw [←map_smul]
  have he : a • z = 0 := Subtype.ext (maps_ext (killed z.val a ha))
  rw [he,map_zero]

variable [CharP K 2] [IsNoetherianRing R] [Module.Finite K (U.space 0)]
include L

theorem ordinary_finite (m n : ℕ) : Module.Finite K (All U m n) := by
  let := ext_finite L n (sourcePresentation L m)
  exact finite_length L m (killed_all (U := U) (n := n))

theorem degree_finite (m n : ℕ) (j : ℤ) : Module.Finite K (Degree U m n j) := by
  let := ordinary_finite L m n
  exact Module.Finite.of_injective _ (forget U m n j).range.subtype_injective

theorem piece_finite (m n : ℕ) (j : ℤ) : Module.Finite K (Piece U m n j) := by
  let := ordinary_finite L m n
  exact Module.Finite.of_injective _ (forget_injective L m n j)

end
end CharTwo.Canonical.Stage
