import CharTwo.VertexOrbitOpenImage
import CharTwo.VertexOrbitOpenRowSmooth

/-!
# Orbit images and reduction of the stabilizer

The subgroup equations, including the functor on every algebra, are
determined by their ideal. We identify the upper stabilizer with the
actual closed subgroup scheme defined by the vanishing ideal and
distinguish the full stabilizer at positive defect.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A}

theorem equations_ext {U V : G.SubgroupEquations} (he : U.ideal = V.ideal) : U = V := by
  obtain ⟨I,P,hP⟩ := U
  obtain ⟨J,Q,hQ⟩ := V
  change I = J at he
  subst J
  have e : P = Q := by
    funext S _ _
    exact Subgroup.ext (fun g => (hP S g).trans (hQ S g).symm)
  subst Q
  rfl

end
end CharTwo.OrbitOpen

namespace CharTwo.AffineGroup.AlgebraAction
noncomputable section
set_option autoImplicit false
open OrbitOpen
variable {K A B C S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} (Y : G.AlgebraAction B) (y : B →ₐ[K] K)

namespace OrbitRow
variable {Y y} {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D)
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
    [Algebra.FiniteType K B]

open PrimeSpectrum
include h red

theorem lower_image : Set.range (comap (Y.orbitAt y).toRingHom) = locus (charts (Y.orbitAt y)) := by
  let := red.domain
  exact spectrum_image h.locus_embedding (h.lower_charts red)

theorem upper_image :
    Set.range (comap (Y.reducedRight y).val.toRingHom) = locus (charts (Y.reducedRight y).val) := by
  let := red.domain
  let := h.right_finiteType red.smooth
  exact spectrum_image Subtype.val_injective (Y.upper_charts y red)

theorem quotient_image :
    comap h.upper.toRingHom ⁻¹' locus (charts (Y.orbitAt y)) =
      locus (charts (Y.reducedRight y).val) := by
  let := red.domain
  let := h.right_finiteType red.smooth
  exact spectrum_preimage (i := Y.orbitAt y) (j := (Y.reducedRight y).val)
    (σ := h.upper) rfl (h.upper_squares red.smooth) h.locus_embedding
    (h.lower_charts red) Subtype.val_injective (Y.upper_charts y red)

theorem quotient_reduction :
    (Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y) =
      (Hull.immersion (Y.stabilizer y)).equations := by
  let := red.domain
  exact equations_ext ((h.cover_stabilizer_ideal red.smooth).trans
    (Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem.symm))

theorem same_stabilizer_iff {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    Y.schemeStabilizer y = (Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y) ↔
      e = 0 := by
  let := red.domain
  constructor
  · intro he
    apply (h.stabilizer_smooth_iff red hr).mp
    rw [he]
    intro R S _ _ _ _ u
    exact h.cover_stabilizer_smooth red.smooth u
  intro he
  exact equations_ext ((h.stabilizer_ideal_eq ((h.stabilizer_reduced_iff red hr).mpr he)).trans
    (h.cover_stabilizer_ideal red.smooth).symm)

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
