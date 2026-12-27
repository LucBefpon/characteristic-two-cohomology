import PhaseTwo.FieldTestDominant

/-! # Orbit pullbacks and stabilizer fibres under scalar extension -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
open CharTwo.AffineGroup.AlgebraAction
variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
    {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hc : FieldTest.Compatible h X Y) {p : B →ₐ[K] K} {q : C →ₐ[L] L}
    (hp : ∀ b, q (j b) = algebraMap K L (p b))
variable {R : Type} [CommRing R] [Algebra L R] [Algebra K R] [IsScalarTower K L R]

include hp
theorem constant :
    h.point ((Algebra.ofId L R).comp q) = (Algebra.ofId K R).comp p := by
  apply AlgHom.ext
  intro b
  rw [Scalar.Extends.point_apply,AlgHom.comp_apply,hp,AlgHom.comp_apply,
    Algebra.ofId_apply,Algebra.ofId_apply,← IsScalarTower.algebraMap_apply]

include hc
theorem orbit_point (g : (G.extendField L).Point R) :
    h.point (g.eval.comp (Y.orbitAt q)) =
      (G.restrictPoint L R g).eval.comp (X.orbitAt p) := by
  rw [orbitAt_comp,hc,constant h hp,orbitAt_comp,map_inv]

theorem orbit_apply (b : B) : Y.orbitAt q (j b) = (1:L) ⊗ₜ[K] X.orbitAt p b :=
  DFunLike.congr_fun (orbit_point h hc hp (G.extendField L).generic) b

theorem orbit_map :
    Y.orbitAt q = FieldTest.map h (Scalar.Extends.original K L A) (X.orbitAt p) := by
  apply FieldTest.ext h
  intro b
  rw [FieldTest.map_apply,orbit_apply h hc hp]
  rfl

theorem orbit_injective :
    Function.Injective (Y.orbitAt q) ↔ Function.Injective (X.orbitAt p) := by
  constructor
  · intro hi a b he
    apply h.injective
    apply hi
    rw [orbit_apply h hc hp,orbit_apply h hc hp,he]
  rw [orbit_map h hc hp]
  exact FieldTest.map_injective h (Scalar.Extends.original K L A)

theorem stabilizer_point (g : (G.extendField L).Point R) :
    g ∈ (Y.schemeStabilizer q).points R ↔
      G.restrictPoint L R g ∈ (X.schemeStabilizer p).points R := by
  rw [← SubgroupEquations.range,← SubgroupEquations.range,
    schemeStabilizer_test,schemeStabilizer_test,← orbitAt_comp,← orbitAt_comp,
    ← (FieldTest.point_injective h).eq_iff,orbit_point h hc hp,constant h hp]

end
end PhaseTwo.KernelField
