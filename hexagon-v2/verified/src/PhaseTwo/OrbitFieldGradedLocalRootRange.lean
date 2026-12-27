import PhaseTwo.OrbitFieldGradedLocalRootPoints

/-! # Integration on closures is exactly equality of the two regular orbit images -/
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

omit [Algebra.FiniteType K A] in
theorem quotient_root_iff {B : Type} [CommRing B] [Algebra K B] [IsReduced A]
    {P : Ideal B} {g : B →ₐ[K] A} (hP : RingHom.ker g.toRingHom = P)
    {b : B} {a : A} (he : g b = a^2) :
    (∃ z : B ⧸ P, z^2 = Ideal.Quotient.mk P b) ↔ a ∈ g.range := by
  subst P
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow] at hz
    have hc : g (c^2-b) = 0 := Ideal.Quotient.eq.mp hz
    rw [map_sub,he,map_pow,sub_eq_zero] at hc
    exact ⟨c,sq_injective K hc⟩
  rintro ⟨c,rfl⟩
  refine ⟨Ideal.Quotient.mk _ c,?_⟩
  rw [← map_pow]
  apply Ideal.Quotient.eq.mpr
  change g (c^2 - b) = 0
  rw [map_sub,he,map_pow,sub_eq_zero]
  rfl

variable {p : G.Cone →ₐ[K] K} {q : G.Involutions →ₐ[K] K}
    (hp : Paired red p q)
    (hi : Orbit.ideal (G.coneAction red.smooth) p = I)
    (hj : Orbit.ideal (G.involutionAction red.smooth) q = J)
include f hp

include hi in
theorem exponential_range :
    (∃! u : (G.Involutions ⧸ J) →ₐ[K] G.Cone ⧸ I, Exponential red u) ↔
      ((G.involutionAction red.smooth).orbitAt q).range ≤ ((G.coneAction red.smooth).orbitAt p).range := by
  let := Smooth.reduced (G := G) red.smooth
  rw [exponential_iff f]
  constructor
  · rintro h _ ⟨b,rfl⟩
    exact (quotient_root_iff hi ((paired_orbit hp).forward_eq b)).mp (h b)
  exact fun h b => (quotient_root_iff hi ((paired_orbit hp).forward_eq b)).mpr (h ⟨b,rfl⟩)

include hj in
theorem logarithm_range :
    (∃! v : (G.Cone ⧸ I) →ₐ[K] G.Involutions ⧸ J, Logarithm red v) ↔
      ((G.coneAction red.smooth).orbitAt p).range ≤ ((G.involutionAction red.smooth).orbitAt q).range := by
  let := Smooth.reduced (G := G) red.smooth
  rw [logarithm_iff f]
  constructor
  · rintro h _ ⟨a,rfl⟩
    exact (quotient_root_iff hj ((paired_orbit hp).backward_eq a)).mp (h a)
  exact fun h a => (quotient_root_iff hj ((paired_orbit hp).backward_eq a)).mpr (h ⟨a,rfl⟩)

include hi hj in
theorem integration_range :
    (∃! e : (G.Involutions ⧸ J) ≃ₐ[K] G.Cone ⧸ I, Integrates red e) ↔
      ((G.involutionAction red.smooth).orbitAt q).range = ((G.coneAction red.smooth).orbitAt p).range := by
  rw [integration_iff_both f,exponential_range f hp hi,logarithm_range f hp hj,le_antisymm_iff]

end
end PhaseTwo.OrbitFieldGradedLocal
