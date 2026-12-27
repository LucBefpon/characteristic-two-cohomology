import PhaseTwo.DRepresentable
import PhaseTwo.KernelField

/-! # Pointwise adjoint criterion for the natural integration family -/
namespace PhaseTwo.LineFamily
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Extension.TangentAndRees
open SquarePair
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.AstraSprint.TheoremD CharTwo.Extension.OrbitGeometry
open LineField KernelField

def PreservesKernels (u : Family G) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2]
    (x : Null (G.extendField L)) (t : L), Fixes x (values red L u (scale x t))

theorem scalar_fixes [PerfectRing K 2] (ha : DerivedCover.Absolute red)
    (x : Null G) (t : K) : Fixes x (LineField.exp red (scale x t)) := by
  obtain ⟨φ,hφ,_⟩ := exists_perfect red x
  have hl := (line_test red x hφ).mp (of_absolute red (value_one red x hφ) ha)
  intro v hv
  have he := hl K (linePoint K t) v.val.lin v.property ((DLine.field_bracket x.val v).mpr hv)
  rw [exp_line red x hφ] at he
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [localAd_lin]
  exact LinearMap.congr_fun he a

theorem preserves_iff (u : Family G) (hn : Natural u) (hu : Integrates red u) :
    PreservesKernels red u ↔ DerivedCover.Absolute red := by
  rw [LineFamily.unique red u hn hu]
  constructor
  · intro h
    let L := AlgebraicClosure K
    apply (closed_iff red L).mpr
    intro z y hy
    have he := h L z 1
    rw [canonical_values,show scale z (1:L) = z from Subtype.ext (one_smul L z.val),
      exp_closed,(pair_closed _ _ _).mp hy] at he
    exact he
  intro ha L _ _ _ _ x t
  rw [canonical_values]
  exact scalar_fixes (red.extendField L) (((theoremD_extension L red).out 1 2).mp ha) x t

theorem dense_test (u : Family G) (hn : Natural u) (hu : Integrates red u)
    (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2]
    (x : Null (G.extendField L)) (hd : Dense (red.extendField L) x) :
    Fixes x (values red L u x) ↔ DerivedCover.Absolute red := by
  rw [LineFamily.unique red u hn hu,canonical_values]
  exact dense_extension_iff red L (exp_paired (red.extendField L) x) hd

end
end PhaseTwo.LineFamily
