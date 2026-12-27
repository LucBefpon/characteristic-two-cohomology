import PhaseTwo.KernelFieldDominant
import PhaseTwo.PointField

/-! # A single dense kernel test over the minimal partner field of either generic point -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)
    [Field L] [Algebra K L] [CharP L 2]
open PointField SquarePair

/-- A generic point becomes a dense pair over its own minimal partner field. -/
theorem minimal_forward (p : G.Cone →ₐ[K] L) (hi : Function.Injective p) :
    let E := forwardField red p
    FiniteDimensional L E ∧ IsPurelyInseparable L E ∧
    (∀ z : E, z^2 ∈ Set.range (algebraMap L E)) ∧
    letI := Algebra.compHom E (algebraMap K L)
    letI := IsScalarTower.of_compHom K L E
    let u := (IsScalarTower.toAlgHom K L E).comp p
    ∃! v : G.Involutions →ₐ[K] E, Paired red u v ∧
      Dense (red.extendField E) (nullEquiv red E u) ∧
      (Fixes (nullEquiv red E u) (involEquiv red E v) ↔ DerivedCover.Absolute red) := by
  let E := forwardField red p
  let := Algebra.compHom E (algebraMap K L)
  let := IsScalarTower.of_compHom K L E
  let u := (IsScalarTower.toAlgHom K L E).comp p
  have hu : Function.Injective u := (IsScalarTower.toAlgHom K L E).injective.comp hi
  obtain ⟨v,hv,hh⟩ := (forward_universal red E p).mp ⟨AlgHom.id _ _⟩
  exact ⟨forward_finite red p,SquareField.purely_inseparable _,SquareField.exponent _,
    v,⟨hv,(dense_coordinates red u).mpr (generic_dense red hu),generic_test red hv hu⟩,
    fun w hw => hh w hw.1⟩

theorem minimal_backward (q : G.Involutions →ₐ[K] L) (hi : Function.Injective q) :
    let E := backwardField red q
    FiniteDimensional L E ∧ IsPurelyInseparable L E ∧
    (∀ z : E, z^2 ∈ Set.range (algebraMap L E)) ∧
    letI := Algebra.compHom E (algebraMap K L)
    letI := IsScalarTower.of_compHom K L E
    let v := (IsScalarTower.toAlgHom K L E).comp q
    ∃! u : G.Cone →ₐ[K] E, Paired red u v ∧
      Dense (red.extendField E) (nullEquiv red E u) ∧
      (Fixes (nullEquiv red E u) (involEquiv red E v) ↔ DerivedCover.Absolute red) := by
  let E := backwardField red q
  let := Algebra.compHom E (algebraMap K L)
  let := IsScalarTower.of_compHom K L E
  let v := (IsScalarTower.toAlgHom K L E).comp q
  have hv : Function.Injective v := (IsScalarTower.toAlgHom K L E).injective.comp hi
  obtain ⟨u,hu,hh⟩ := (backward_universal red E q).mp ⟨AlgHom.id _ _⟩
  have hi' : Function.Injective u := hu.injective_iff.mpr hv
  exact ⟨backward_finite red q,SquareField.purely_inseparable _,SquareField.exponent _,
    u,⟨hu,(dense_coordinates red u).mpr (generic_dense red hi'),generic_test red hu hi'⟩,
    fun w hw => hh w hw.1⟩

end
end PhaseTwo.KernelField
