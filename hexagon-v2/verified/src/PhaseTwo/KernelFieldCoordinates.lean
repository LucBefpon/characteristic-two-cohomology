import PhaseTwo.KernelFieldGeneric
import PhaseTwo.KernelFieldAbsolute
import PhaseTwo.KernelFieldSquares
import PhaseTwo.SquarePairInjective

/-! # Intrinsic coordinates for a rational pair over any field extension -/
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

def nullEquiv (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    (G.Cone →ₐ[K] L) ≃ Null (G.extendField L) :=
  letI := (Geometric.reductions (R := L) red).1
  (FieldTest.points (G.scalarCone_extends L red.smooth)).trans (nullPoints _).symm

def involEquiv (L : Type) [Field L] [Algebra K L] [CharP L 2] :
    (G.Involutions →ₐ[K] L) ≃ Invol (G.extendField L) :=
  letI := (Geometric.reductions (R := L) red).2
  (FieldTest.points (G.scalarI_extends L)).trans (G.extendField L).involutionPoints

theorem dense_group {x : Null G} {y : Invol G} (hp : Pair red x y) :
    Dense red x ↔ Function.Injective
      ((G.involutionAction red.smooth).orbitAt (involutionEval y.val y.property)) :=
  (orbit_pair red hp).injective_iff

theorem pair_coordinates (p : G.Cone →ₐ[K] L) (q : G.Involutions →ₐ[K] L) :
    Pair (red.extendField L) (nullEquiv red L p) (involEquiv red L q) ↔ SquarePair.Paired red p q := by
  obtain ⟨x,rfl⟩ := (nullEquiv red L).symm.surjective p
  obtain ⟨y,rfl⟩ := (involEquiv red L).symm.surjective q
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  obtain ⟨hc,hi⟩ := Geometric.reductions (R := L) red
  exact SquarePair.paired_base red L (atNull x) (involutionEval y.val y.property)

theorem dense_coordinates (p : G.Cone →ₐ[K] L) :
    Dense (red.extendField L) (nullEquiv red L p) ↔ DenseAt (G.coneAction red.smooth) p := by
  obtain ⟨x,rfl⟩ := (nullEquiv red L).symm.surjective p
  rw [Equiv.apply_symm_apply]
  let := (Geometric.reductions (R := L) red).1
  exact fieldOrbit_injective (G.scalarCone_extends L red.smooth)
    (fun _ _ _ _ _ => G.scalarCone_point L red.smooth) (atNull x)

theorem dense_group_coordinates (q : G.Involutions →ₐ[K] L) :
    let y := involEquiv red L q
    Function.Injective (((G.extendField L).involutionAction (red.extendField L).smooth).orbitAt
      (involutionEval y.val y.property)) ↔ DenseAt (G.involutionAction red.smooth) q := by
  obtain ⟨y,rfl⟩ := (involEquiv red L).symm.surjective q
  rw [Equiv.apply_symm_apply]
  let := (Geometric.reductions (R := L) red).2
  exact fieldOrbit_injective (G.scalarI_extends L) (G.scalarI_point L red.smooth)
    (involutionEval y.val y.property)

theorem dense_pair {p : G.Cone →ₐ[K] L} {q : G.Involutions →ₐ[K] L}
    (hp : SquarePair.Paired red p q) :
    DenseAt (G.coneAction red.smooth) p ↔ DenseAt (G.involutionAction red.smooth) q :=
  (dense_coordinates red p).symm.trans
    ((dense_group _ ((pair_coordinates red _ _).mpr hp)).trans (dense_group_coordinates red q))

theorem dense_coords_iff {p : G.Cone →ₐ[K] L} {q : G.Involutions →ₐ[K] L}
    (hp : SquarePair.Paired red p q) (hd : DenseAt (G.coneAction red.smooth) p) :
    Fixes (nullEquiv red L p) (involEquiv red L q) ↔ DerivedCover.Absolute red :=
  dense_extension_iff red L ((pair_coordinates red p q).mpr hp) ((dense_coordinates red p).mpr hd)

end
end PhaseTwo.KernelField
