import PhaseTwo.KernelFieldFinite
import PhaseTwo.KernelFieldMinimal
import PhaseTwo.KernelFieldCentral

/-! # Theorem D (3) over all characteristic-two fields, on paired points and lines -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000


open CharTwo.AstraSprint Polynomial
open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) (x : Null G) {φ : (additiveLine K).Hom G}
    (hφ : Canonical red x φ)

include hφ in
theorem dense_line_iff (hd : Dense red x) : LineTest x φ ↔ DerivedCover.Absolute red :=
  (line_test red x hφ).symm.trans (dense_iff red (value_one red x hφ) hd)

/-- For a dense Lie point we can test over the minimal field defining its entire canonical line. -/
theorem dense_line_minimal (hd : Dense red x) :
    let E := LineField.field red x
    let z := extendNull red E x
    ∃! φ, Canonical (red.extendField E) z φ ∧ (LineTest z φ ↔ DerivedCover.Absolute red) := by
  obtain ⟨u,hu,he⟩ := over_minimal red x
  let E := LineField.field red x
  have hd' := (dense_extend E red x).mpr hd
  exact ⟨u,⟨hu,(dense_line_iff _ _ hu hd').trans ((theoremD_extension E red).out 2 1)⟩,
    fun w hw => he w hw.1⟩

/-- A finite extension supplies a dense canonical line, even for nonsplit groups.
The second step is purely inseparable of exponent at most one. -/
theorem one_finite_line :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
    ∃ z, Dense (red.extendField E) z ∧
    let D := LineField.field (red.extendField E) z
    let w := extendNull (red.extendField E) D z
    FiniteDimensional E D ∧ IsPurelyInseparable E D ∧
    (∀ t : D, t^2 ∈ Set.range (algebraMap E D)) ∧ Dense ((red.extendField E).extendField D) w ∧
    ∃! φ, Canonical ((red.extendField E).extendField D) w φ ∧
      (LineTest w φ ↔ DerivedCover.Absolute red) := by
  obtain ⟨E,hf,z,_,_,hd,_⟩ := one_finite red
  obtain ⟨u,⟨hu,h⟩,he⟩ := dense_line_minimal (red.extendField E) z hd
  exact ⟨E,hf,z,hd,LineField.finite _ _,LineField.purely_inseparable _ _,LineField.exponent _ _,
    (dense_extend _ _ _).mpr hd,u,⟨hu,h.trans ((theoremD_extension E red).out 2 1)⟩,
    fun w hw => he w ⟨hw.1,hw.2.trans ((theoremD_extension E red).out 1 2)⟩⟩

theorem all_lines_iff :
    DerivedCover.Absolute red ↔
      ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] x φ,
        Canonical (red.extendField L) x φ → LineTest x φ := by
  constructor
  · intro h L _ _ _ z ψ hψ
    exact (line_test _ _ hψ).mp ((all_iff red).mp h L _ _ (value_one _ _ hψ))
  intro h
  let L := AlgebraicClosure K
  apply (closed_iff red L).mpr
  intro z y hy
  obtain ⟨ψ,hψ,_⟩ := canonical_closed (red.extendField L) z
  rw [← (pair_closed _ _ _).mp hy,(pair_closed _ _ _).mp (value_one _ _ hψ)]
  exact (line_test _ _ hψ).mpr (h L _ _ hψ)

theorem criteria : List.TFAE [
    DerivedCover.Absolute red,
    ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] (x y),
      Pair (red.extendField L) x y → Fixes x y,
    ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] (x y),
      Pair (red.extendField L) x y → FixesOnTests x y,
    ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] (x y),
      Pair (red.extendField L) x y → EqualStabilizers (red.extendField L) x y,
    ∀ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E →
      ∀ x y, Pair (red.extendField E) x y → Fixes x y,
    ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] x φ,
      Canonical (red.extendField L) x φ → LineTest x φ,
    ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] x φ,
      Canonical (red.extendField L) x φ → DLine.Centralizes φ (LieStab (red.extendField L) x),
    ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] x φ,
      Canonical (red.extendField L) x φ →
        DLine.Centralizes φ (GroupStab (red.extendField L) (value φ 1))] := by
  tfae_have 1 ↔ 2 := all_iff red
  tfae_have 1 ↔ 3 := all_tests_iff red
  tfae_have 1 ↔ 4 := all_stabilizers_iff red
  tfae_have 1 ↔ 5 := finite_iff red
  tfae_have 1 ↔ 6 := all_lines_iff red
  tfae_have 6 ↔ 7 := ⟨fun h L _ _ _ z ψ hψ => (central_lie _ _ hψ).mp
    ((line_test _ _ hψ).mpr (h L z ψ hψ)),fun h L _ _ _ z ψ hψ => (line_test _ _ hψ).mp
    ((central_lie _ _ hψ).mpr (h L z ψ hψ))⟩
  tfae_have 6 ↔ 8 := ⟨fun h L _ _ _ z ψ hψ => (central_group _ _ hψ).mp
    ((line_test _ _ hψ).mpr (h L z ψ hψ)),fun h L _ _ _ z ψ hψ => (line_test _ _ hψ).mp
    ((central_group _ _ hψ).mpr (h L z ψ hψ))⟩
  tfae_finish

end
end PhaseTwo.KernelField

