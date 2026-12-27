import PhaseTwo.OrbitFieldPolynomial

/-! # Homogeneous ideals of forms of geometric closures, including finite fields -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
open CharTwo.Symbol CharTwo.ExtensionA204.FaceAndDoubleRees
open Presentation
variable (c : ConeForm red I x) (g : GroupForm red J x) (f : Forms red I J x)

omit [CharP L 2] [IsAlgClosed L] in
theorem component_decompose (red : G.Reductive) (y : G.Cone) :
    ∃ N : ℕ, ∑ q ∈ Finset.range N, component red q y = y := by
  obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective y
  refine ⟨p.totalDegree + 1,?_⟩
  simp_rw [component_apply]
  rw [← map_sum,MvPolynomial.sum_homogeneousComponent]

include c in
theorem ConeForm.component_mem (q : ℕ) {y : G.Cone} (hy : y ∈ I) :
    component red q y ∈ I := by
  have h := closure_homogeneous x.property (Rep.scalable (red.extendField L) x.property)
  have hs := (isDilationStable_iff_isHomogeneous _ _).mpr h
  have hz : G.scalarCone L red.smooth y ∈ RingHom.ker (quotient x.property).toRingHom := by
    rw [← c.presentation.kernel]
    exact Ideal.mem_map_of_mem _ hy
  rw [← c.presentation.scalar.map_mem_iff,c.presentation.kernel,← component_scalar red L]
  exact coneProj_mem_of_dilationStable _ hs hz q

include c in
theorem ConeForm.homogeneous : IsHomogeneousConeIdeal G I := by
  intro y hy
  obtain ⟨n,hn⟩ := component_decompose red y
  exact ⟨n,fun q => component red q y,
    fun q _ => ⟨OrbitField.component_mem red q y,c.component_mem q hy⟩,hn.symm⟩

end
end PhaseTwo.OrbitField
