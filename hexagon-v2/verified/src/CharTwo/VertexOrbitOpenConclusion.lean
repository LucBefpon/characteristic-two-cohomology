import CharTwo.VertexOrbitOpenFinite
import CharTwo.VertexOrbitOpenTruncated
import CharTwo.VertexOrbitOpenSupport
import CharTwo.DegreeTheorem

/-!
# The complete geometric and field statements for one orbit row

The upper and lower opens use the actual pullback rings. The two maps
from G, their quotient map, the pointed fibre and the reduction C_red
are fixed terms in the statement. The pointwise identification with
the affine model is natural on arbitrary rings.
-/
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

structure GeometricDegrees (h : Y.OrbitRow y f F D) (red : G.Reductive) (e : ℕ) : Prop where
  fields : h.Conclusions red e
  lower_image : Set.range (PrimeSpectrum.comap (Y.orbitAt y).toRingHom) =
    locus (charts (Y.orbitAt y))
  upper_image : Set.range (PrimeSpectrum.comap (Y.reducedRight y).val.toRingHom) =
    locus (charts (Y.reducedRight y).val)
  inverse_image : PrimeSpectrum.comap h.upper.toRingHom ⁻¹' locus (charts (Y.orbitAt y)) =
    locus (charts (Y.reducedRight y).val)
  reduction : (Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y) =
    (Hull.immersion (Y.stabilizer y)).equations
  equal : Y.schemeStabilizer y =
    (Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y) ↔ e = 0
  lower : Homogeneous (Y.schemeStabilizer y) (h.lowerProjection red)
  upper : Homogeneous ((Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y))
    (Y.upperProjection y red)
  triangle : (h.quotientMap red).comp (Y.upperProjection y red) = h.lowerProjection red
  finite : FiniteCover (h.quotientMap red) h.upper (2^e)
  lower_smooth : (Y.lowerOpen y).Smooth
  upper_smooth : (Y.upperOpen y).Smooth
  lower_map_smooth : (h.lowerProjection red).Smooth ↔ e = 0
  upper_map_smooth : (Y.upperProjection y red).Smooth
  functions : (h.quotientFunctions red).symm.toAlgHom =
    restrictGlobal K (charts (Y.reducedRight y).val)
  fiber : Homogeneous (inside (Y.schemeStabilizer y)
    ((Y.coverAction y red.smooth).schemeStabilizer (Y.coverPoint y))) (h.fiberOver red)
  length : Module.finrank K h.quotientFiberRing = 2^e
  model : ∃ u : Truncated.Model K e ≃ₐ[K] h.quotientFiberRing,
    h.quotientFiberAug.comp u.toAlgHom = Truncated.origin K e
  represent : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (p : h.quotientFiberRing →ₐ[K] S) (u : S →ₐ[K] T),
    h.quotientFiberSpec red T (u.comp p) =
      (h.quotientFiber red).map u (h.quotientFiberSpec red S p)
  pointed : ∀ (S : Type) [CommRing S] [Algebra K S],
    h.quotientFiberSpec red S ((Algebra.ofId K S).comp h.quotientFiberAug) =
      fiberPoint (h.quotient_commutes red) S
  product : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (u : S →ₐ[K] T) (x : G.Point S × (h.quotientFiber red).obj S),
    (h.quotientProduct red S x).val.1 = x.1 ∧
    changeMap u (h.quotientProduct red S x) =
      h.quotientProduct red T (Point.extend u x.1,(h.quotientFiber red).map u x.2)

theorem geometric_degrees {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    h.GeometricDegrees red e where
  fields := h.conclusions red hr
  lower_image := h.lower_image red
  upper_image := h.upper_image red
  inverse_image := h.quotient_image red
  reduction := h.quotient_reduction red
  equal := h.same_stabilizer_iff red hr
  lower := h.lower_quotient red
  upper := h.upper_quotient red
  triangle := h.quotient_commutes red
  finite := h.quotient_finite red hr
  lower_smooth := by intro R S _ _ _ _ u; exact h.lower_smooth red u
  upper_smooth := by intro R S _ _ _ _ u; exact h.upper_smooth red u
  lower_map_smooth := h.lowerProjection_smooth_iff red hr
  upper_map_smooth := by intro R S _ _ _ _ u; exact h.upperProjection_smooth red u
  functions := h.quotientFunctions_inverse red
  fiber := h.scheme_fiber red
  length := (h.quotientFiber_model red hr).1
  model := (h.quotientFiber_model red hr).2
  represent p u := h.quotientFiberSpec_natural red p u
  pointed _ _ _ := h.quotientFiberSpec_origin red
  product u x := ⟨h.quotientProduct_over red x,h.quotientProduct_natural red u x⟩

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
