import PhaseTwo.KernelFieldCoordinates
import PhaseTwo.SquarePairGeneric

/-! # Every realization of the generic point belongs to a dense geometric orbit -/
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

/-- The generic element of the geometric group acting on a dense orbit point
gives a generic point of the cone whose own orbit is dense. -/
theorem generic_realization :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (p : G.Cone →ₐ[K] E),
      Function.Injective p ∧ DenseAt (G.coneAction red.smooth) p := by
  let F := AlgebraicClosure K
  let R := F ⊗[K] A
  let : IsDomain R := (red.extendField F).domain
  let E := FractionRing R
  let := Algebra.compHom E (algebraMap K F)
  let := IsScalarTower.of_compHom K F E
  let := charP_of_injective_algebraMap (algebraMap K E).injective 2
  let := (Geometric.reductions (R := F) red).1
  let := (Geometric.reductions (R := E) red).1
  let X := G.coneAction red.smooth
  let Y := (G.extendField F).coneAction (red.extendField F).smooth
  let h := G.scalarCone_extends F red.smooth
  obtain ⟨x,_,_,hd⟩ := exists_dense (red.extendField F)
  let z := atNull x
  let g : (G.extendField F).Point E := ⟨SquarePair.generic F R⟩
  let p := h.point (g.eval.comp (Y.orbitAt z))
  have hi : Function.Injective g.eval := IsFractionRing.injective R E
  refine ⟨E,_,_,p,hi.comp ((show Function.Injective (Y.orbitAt z) from hd).comp h.injective),?_⟩
  have hy : FieldTest.Compatible h X Y := fun _ _ _ _ _ => G.scalarCone_point F red.smooth
  have hm := (fieldOrbit_injective h hy z).mp hd
  let i := IsScalarTower.toAlgHom K F E
  have ht := (dense_transport X _ i).mpr hm
  have hp : p = X.point (i.comp (h.point z)) (G.restrictPoint F E g⁻¹) := by
    unfold p
    rw [Y.orbitAt_comp,hy]
    rfl
  rw [hp]
  exact dense_translate (G.scalarCone_extends E red.smooth)
    (Y := (G.extendField E).coneAction (red.extendField E).smooth)
    (fun _ _ _ _ _ => G.scalarCone_point E red.smooth) ht _

omit [CharP L 2] in
theorem generic_dense {p : G.Cone →ₐ[K] L} (hp : Function.Injective p) :
    DenseAt (G.coneAction red.smooth) p := by
  let := (SquarePair.domains red).1
  obtain ⟨E,t,a,q,hq,hd⟩ := generic_realization red
  exact (generic_iff _ p q hp hq).mpr hd

theorem generic_test {p : G.Cone →ₐ[K] L} {q : G.Involutions →ₐ[K] L}
    (hp : SquarePair.Paired red p q) (hi : Function.Injective p) :
    Fixes (nullEquiv red L p) (involEquiv red L q) ↔ DerivedCover.Absolute red :=
  dense_coords_iff red hp (generic_dense red hi)

theorem generic_test_group {p : G.Cone →ₐ[K] L} {q : G.Involutions →ₐ[K] L}
    (hp : SquarePair.Paired red p q) (hi : Function.Injective q) :
    Fixes (nullEquiv red L p) (involEquiv red L q) ↔ DerivedCover.Absolute red :=
  generic_test red hp (hp.injective_iff.mpr hi)

end
end PhaseTwo.KernelField
