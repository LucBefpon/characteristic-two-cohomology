import PhaseTwo.GroundSectionPresentation

/-! # The linear projection to an individual section summand -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {F : (G.extendField L).Flag} {d : F.Data}
    {R : Type} [CommRing R] [Algebra K R]
    {X : G.frobeniusTwist.AlgebraAction R}
    {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (p : Isomorphism d X J P)

def project (i : d.Λ) : Module.End K R :=
  p.equiv.symm.toLinearMap.comp (((family d).incl i).comp
    (((family d).component i).comp p.equiv.toLinearMap))

theorem equiv_project (i : d.Λ) (x : R) :
    p.equiv (project p i x) = (family d).incl i ((family d).component i (p.equiv x)) :=
  p.equiv.apply_symm_apply _

theorem at_index (i : d.Λ) (x : R) :
    read d i (p.equiv (project p i x)) = read d i (p.equiv x) := by
  rw [equiv_project,GroundSection.read,LinearMap.comp_apply,IndexedAlgebra.component_incl]
  rfl

theorem away {i j : d.Λ} (h : j ≠ i) (x : R) :
    read d j (p.equiv (project p i x)) = 0 := by
  rw [equiv_project,GroundSection.read,LinearMap.comp_apply,IndexedAlgebra.component_other _ h,map_zero]

theorem read_ext {x y : R} (h : ∀ i, read d i (p.equiv x) = read d i (p.equiv y)) : x = y :=
  p.equiv.injective (Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext h)))

theorem idempotent (i : d.Λ) : (project p i).comp (project p i) = project p i := by
  ext x
  apply p.equiv.injective
  rw [LinearMap.comp_apply,equiv_project,equiv_project,IndexedAlgebra.component_incl]

theorem disjoint {i j : d.Λ} (h : i ≠ j) : (project p i).comp (project p j) = 0 := by
  ext x
  apply p.equiv.injective
  rw [LinearMap.comp_apply,equiv_project,equiv_project,IndexedAlgebra.component_other _ h,
    LinearMap.zero_apply,map_zero,map_zero]

theorem total (x : R) :
    ∑ i ∈ (p.equiv x).val.coeff.support, project p i x = x := by
  apply p.equiv.injective
  rw [map_sum]
  simp only [equiv_project]
  exact (family d).total _

theorem support (x : R) :
    (Function.support fun i => project p i x).Finite := by
  refine (p.equiv x).val.coeff.support.finite_toSet.subset ?_
  intro i hi
  change i ∈ (p.equiv x).val.coeff.support
  apply Finsupp.mem_support_iff.mpr
  intro he
  apply hi
  apply p.equiv.injective
  rw [equiv_project,show (family d).component i (p.equiv x) = 0 from Subtype.ext he,
    map_zero,map_zero]

end
end PhaseTwo.WeightBlock
