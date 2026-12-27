import CharTwo.VertexOrbitOpenProjection
import CharTwo.DegreeStabilizer

/-!
# Smoothness in both rows

Both open orbits are smooth. The upper parametrization G → G/J
is smooth. The lower parametrization G → G/C is smooth exactly in
defect zero. The test criterion is lifting through arbitrary
square-zero surjections of commutative K-algebras.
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

include h red in
theorem lower_smooth [Algebra.FiniteType K B] : (Y.lowerOpen y).Smooth := by
  let := red.domain
  intro S T _ _ _ _ u
  exact orbit_smooth Y y h.locus_embedding u

variable [Algebra.FiniteType K B]

include h red in
theorem upper_smooth : (Y.upperOpen y).Smooth := by
  let := red.domain
  let := h.right_finiteType red.smooth
  have hi : Function.Injective ((Y.coverAction y red.smooth).orbitAt (Y.coverPoint y)) := by
    rw [Y.cover_orbit y red.smooth]
    exact Subtype.val_injective
  have hs : (OrbitOpen.orbit (Y.coverAction y red.smooth) (Y.coverPoint y)).Smooth := by
    intro S T _ _ _ _ u
    exact orbit_smooth _ _ hi u
  unfold OrbitOpen.orbit at hs
  rw [Y.cover_orbit y red.smooth] at hs
  intro S T _ _ _ _ u
  exact hs u

include h in
theorem upperProjection_smooth : (Y.upperProjection y red).Smooth := by
  let := red.domain
  let := h.right_finiteType red.smooth
  intro S T _ _ _ _ u
  exact smooth_parameter _ _ red.smooth (Y.cover_dense y red.smooth) h.right_dimension
    (h.cover_rank red.smooth) (Y.cover_orbit y red.smooth) (Y.upper_charts y red) u

theorem lowerProjection_smooth_iff {e : ℕ}
    (hr : Module.finrank K (LinearMap.range (Y.orbitDifferential y)) + e = D) :
    (h.lowerProjection red).Smooth ↔ e = 0 := by
  constructor
  · exact fun hs => (h.stabilizer_smooth_iff red hr).mp ((h.lower_quotient red).smooth_stabilizer hs)
  intro he
  rw [he,Nat.add_zero] at hr
  let := h.domain
  intro S T _ _ _ _ u
  exact smooth_parameter Y y red.smooth (fun b hb => h.detects b (fun g _ => hb g))
    h.dimension hr rfl (h.lower_charts red) u

end OrbitRow
end
end CharTwo.AffineGroup.AlgebraAction
