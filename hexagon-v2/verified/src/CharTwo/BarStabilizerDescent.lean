import CharTwo.VertexOrbitInvariantRing
import CharTwo.BarJacobsonConstants

/-!
# Rational descent for a reduced scheme stabilizer

If the stabilizer scheme is reduced, invariance under the reduced subgroup
implies equality on scheme-theoretic fibers, even over test algebras with
nilpotents. Thus ordinary descent through the tensor square of fraction
fields applies with no Frobenius power.
-/

namespace CharTwo
noncomputable section
set_option autoImplicit false

open scoped TensorProduct
open Algebra.TensorProduct
variable {K A B C S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S]

/-- Exact descent of a regular function constant on all test-algebra fibers
of a dominant map of integral affine schemes. -/
theorem Fiber.descend_exact [IsDomain A] (f : B →ₐ[K] A) (hf : Function.Injective f)
    (a : A) (hc : ∀ {T : Type} [CommRing T] [Algebra K T] (p q : A →ₐ[K] T),
      p.comp f = q.comp f → p a = q a) :
    ∃ b c : B, c ≠ 0 ∧ a * f c = f b := by
  let := Function.Injective.isDomain f hf
  let E := FractionRing B
  let L := FractionRing A
  let : Algebra E L := (Jacobson.incl L f.toRingHom hf).toAlgebra
  have extend (b : B) :
      algebraMap E L (algebraMap B E b) = algebraMap A L (f b) :=
    Jacobson.incl_apply L f.toRingHom hf b
  have : IsScalarTower K E L := by
    apply IsScalarTower.of_algebraMap_eq
    intro k
    rw [IsScalarTower.algebraMap_apply K B E, extend, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K A L]
  let l : L →ₐ[E] L ⊗[E] L := includeLeft
  let r : L →ₐ[E] L ⊗[E] L := includeRight
  let t := IsScalarTower.toAlgHom K A L
  let p := (l.restrictScalars K).comp t
  let q := (r.restrictScalars K).comp t
  have he : p.comp f = q.comp f := by
    apply AlgHom.ext
    intro b
    change l (algebraMap A L (f b)) = r (algebraMap A L (f b))
    rw [← extend, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨z, hz⟩ := Fiber.tensor_equalizer (F := E) (L := L)
    (x := algebraMap A L a) (hc p q he)
  obtain ⟨b, c, hne, hbc⟩ := IsFractionRing.div_surjective B z
  have hn := map_ne_zero_of_mem_nonZeroDivisors (algebraMap B E)
    (IsFractionRing.injective B E) hne
  have hh := congrArg (algebraMap E L) ((div_eq_iff hn).mp hbc)
  rw [map_mul, extend, extend, hz, ← map_mul] at hh
  exact ⟨b, c, nonZeroDivisors.ne_zero hne, IsFractionRing.injective A L hh.symm⟩

namespace AffineGroup.AlgebraAction

variable {G : AffineGroup K A} (X : G.AlgebraAction B) (y : B →ₐ[K] K)

/-- The difference between two orbit parameters is in the scheme stabilizer
without any reducedness hypothesis on the test algebra. -/
theorem fiber_schemeStabilizer (g h : G.Point S)
    (he : g.eval.comp (X.orbitAt y) = h.eval.comp (X.orbitAt y)) :
    g⁻¹ * h ∈ (X.schemeStabilizer y).points S := by
  rw [← SubgroupEquations.range, X.schemeStabilizer_test, mul_inv_rev, X.point_mul,
    ← X.orbitAt_comp, ← he, X.orbitAt_comp, ← X.point_mul, mul_inv_cancel, X.point_one]

namespace OrbitRow

variable {X y} {f : C →ₐ[K] X.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : X.OrbitRow y f F D) (hred : IsReduced (X.schemeStabilizer y).Coord)

include h hred

theorem stabilizer_ideal_eq :
    (X.schemeStabilizer y).ideal = Hull.ideal (X.stabilizer y) := by
  rw [← h.stabilizer_reduction]
  apply le_antisymm Ideal.le_radical
  rintro a ⟨n, hn⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsNilpotent.eq_zero
  exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩

theorem invariant_on_fiber (a : X.reducedRight y) (p q : A →ₐ[K] S)
    (he : p.comp (X.orbitAt y) = q.comp (X.orbitAt y)) : p a.val = q a.val := by
  let g : G.Point S := ⟨p⟩
  let z : G.Point S := ⟨q⟩
  have hm := (X.schemeStabilizer y).test S _ |>.mp (X.fiber_schemeStabilizer y g z he)
  rw [h.stabilizer_ideal_eq hred] at hm
  obtain ⟨j, hj⟩ := (Hull.points (X.stabilizer y) (g⁻¹ * z)).mpr hm
  have hfix := a.property S g j
  rw [hj, mul_inv_cancel_left] at hfix
  exact hfix.symm

/-- When the scheme stabilizer is reduced, every function invariant under
the reduced stabilizer already belongs to the rational function field
of the orbit closure. -/
theorem fraction_of_reduced [IsDomain A] :
    ∀ a : X.reducedRight y, ∃ b c : B, c ≠ 0 ∧ a.val * X.orbitAt y c = X.orbitAt y b :=
  fun a => Fiber.descend_exact (X.orbitAt y) h.locus_embedding a.val
    (fun p q => h.invariant_on_fiber hred a p q)

end OrbitRow
end AffineGroup.AlgebraAction

end

end CharTwo
