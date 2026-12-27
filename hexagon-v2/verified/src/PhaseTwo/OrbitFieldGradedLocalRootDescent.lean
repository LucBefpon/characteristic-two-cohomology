import PhaseTwo.OrbitFieldGradedLocalRootChange

/-! # Base change reflects the actual one-sided morphisms and the isomorphism -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000
open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open Orbit SquarePair LineField OrbitField _root_.PhaseTwo.Span
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] {red : G.Reductive} {x : Null (G.extendField L)}
    {I : Ideal G.Cone} {J : Ideal G.Involutions}
    (f : Forms red I J x)

variable {u u' : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I}
    {v v' : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J}

variable (M : Type) [Field M] [Algebra K M] [CharP M 2]

omit [CharP M 2] in
theorem relative_at {B D : Type} [CommRing B] [Algebra K B] [CommRing D] [Algebra M D]
    {i : B →+* D} (s : Scalar.Extends K M i) {b : B} {z : D}
    (hz : z^2 = i b) : b ∈ squares K B := by
  apply OrbitFieldChain.square_of_root (z := s.equiv.symm z)
  exact s.equiv.injective (by rw [map_pow,s.equiv.apply_symm_apply,s.equiv_one,hz])

include f

theorem extended_forms :
    ∃ y : Null ((G.extendField M).extendField (AlgebraicClosure M)), Forms (red.extendField M)
      (I.map (G.scalarCone M red.smooth)) (J.map (G.scalarI M)) y := by
  let N := AlgebraicClosure M
  let := Algebra.compHom N (algebraMap K M)
  let := IsScalarTower.of_compHom K M N
  obtain ⟨z,hz⟩ := f.change N
  obtain ⟨y,hy⟩ := over M red z
  exact ⟨y,(hy.cone_iff I).mp hz.cone,(hy.group_iff J).mp hz.group⟩

theorem exponential_change_iff :
    (∃! a : ((G.extendField M).Involutions ⧸ (J.map (G.scalarI M))) →ₐ[M]
      ((G.extendField M).Cone ⧸ (I.map (G.scalarCone M red.smooth))),
        Exponential (red.extendField M) a) ↔
    ∃! b : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I, Exponential red b := by
  obtain ⟨_,g⟩ := extended_forms f M
  constructor
  · rintro ⟨u,hu,_⟩
    apply (exponential_iff f).mpr
    intro b
    apply (forward_relative f b).mp
    apply relative_at M (scalarLie M red I) (z := u (Ideal.Quotient.mk _ (G.scalarI M b)))
    rw [Scalar.quotient_apply,forward_field]
    exact (Paired.forward_eq hu _).symm
  rintro ⟨u,hu,_⟩
  exact ⟨_,hu.change M,fun _ h => h.unique (hu.change M) g.cone.prime⟩

theorem logarithm_change_iff :
    (∃! a : ((G.extendField M).Cone ⧸ (I.map (G.scalarCone M red.smooth))) →ₐ[M]
      ((G.extendField M).Involutions ⧸ (J.map (G.scalarI M))),
        Logarithm (red.extendField M) a) ↔
    ∃! b : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J, Logarithm red b := by
  obtain ⟨_,g⟩ := extended_forms f M
  constructor
  · rintro ⟨v,hv,_⟩
    apply (logarithm_iff f).mpr
    intro a
    apply (backward_relative f a).mp
    apply relative_at M (scalarGroup M red J) (z := v (Ideal.Quotient.mk _ (G.scalarCone M red.smooth a)))
    rw [Scalar.quotient_apply,backward_field]
    exact (Paired.backward_eq hv _).symm
  rintro ⟨v,hv,_⟩
  exact ⟨_,hv.change M,fun _ h => h.unique (hv.change M) g.group.prime⟩

theorem integration_change_iff :
    (∃! e : ((G.extendField M).Involutions ⧸ (J.map (G.scalarI M))) ≃ₐ[M]
      ((G.extendField M).Cone ⧸ (I.map (G.scalarCone M red.smooth))),
        Integrates (red.extendField M) e) ↔
    ∃! e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I, Integrates red e := by
  obtain ⟨_,g⟩ := extended_forms f M
  rw [integration_iff_both g,exponential_change_iff f M,logarithm_change_iff f M,
    integration_iff_both f]

end
end PhaseTwo.OrbitFieldGradedLocal
