import PhaseTwo.KernelFieldOrbit
import CharTwo.ScalarQuotient

/-! # Orbit closure kernels commute with arbitrary field extension -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)

include h in
theorem kernel_map {D E : Type} [CommRing D] [Algebra K D] [CommRing E] [Algebra L E]
    {k : D →+* E} (w : Scalar.Extends K L k)
    (f : B →ₐ[K] D) (g : C →ₐ[L] E) (e : ∀ b, g (j b) = k (f b)) :
    (RingHom.ker f.toRingHom).map j = RingHom.ker g.toRingHom := by
  apply h.ideal_eq
  · intro b hb
    change f b = 0 at hb
    change g (j b) = 0
    rw [e,hb,map_zero]
  intro x hx u
  change g x = 0 at hx
  change f (h.part u x) = 0
  rw [← h.part_natural w f g e,hx,map_zero]

variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {p : B →ₐ[K] K} {q : C →ₐ[L] L}
    (hp : ∀ b, q (j b) = algebraMap K L (p b))

include hx hp in
theorem ideal_map :
    (RingHom.ker (X.orbitAt p).toRingHom).map j = RingHom.ker (Y.orbitAt q).toRingHom :=
  kernel_map h (Scalar.Extends.original K L A) _ _ (KernelField.orbit_apply h hx hp)

include hx in
theorem ideal_base (p : B →ₐ[K] K) :
    (RingHom.ker (X.orbitAt p).toRingHom).map j =
      RingHom.ker (Y.orbitAt (FieldTest.lift h ((Algebra.ofId K L).comp p))).toRingHom :=
  ideal_map h hx (FieldTest.lift_apply h ((Algebra.ofId K L).comp p))

end
end PhaseTwo.OrbitField
