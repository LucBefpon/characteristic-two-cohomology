import PhaseTwo.HeightIsogenyField
import PhaseTwo.FrobeniusActionExtension
import CharTwo.CentralImages

/-! # Transport of fixed vectors for a possibly nonreduced twisted kernel -/
namespace PhaseTwo.HeightIsogeny
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [Algebra.FiniteType K A] [Algebra.FiniteType K B] {H : AffineGroup K A} {G : AffineGroup K B}
  {π : H.Hom G}

open FrobeniusAction

variable {L : Type} [Field L] [Algebra K L] [CharP L 2]
  {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra L S]
  {e : R →+* S} (h : Scalar.Extends K L e)
  {U : H.frobeniusTwist.AlgebraAction R}
  {V : (H.extendField L).frobeniusTwist.AlgebraAction S}

theorem kernel_point (s : H.Smooth) (t : G.Smooth)
    {D : Type} [CommRing D] [Algebra L D] [Algebra K D] [IsScalarTower K L D]
    {g : (H.extendField L).frobeniusTwist.Point D}
    (hg : (π.scalarExtension L).frobeniusTwist.point g = 1) :
    π.frobeniusTwist.point (H.frobeniusTwist.restrictPoint L D
      ((baseIso (G := H) L s).hom.point g)) = 1 := by
  rw [← π.frobeniusTwist.scalarExtension_point L]
  change G.frobeniusTwist.restrictPoint L D
    (((π.frobeniusTwist.scalarExtension L).comp (baseIso (G := H) L s).hom).point g) = 1
  rw [← baseIso_natural L π s t]
  change G.frobeniusTwist.restrictPoint L D ((baseIso (G := G) L t).hom.point
    ((π.scalarExtension L).frobeniusTwist.point g)) = 1
  rw [hg,map_one,map_one]

variable (s : H.Smooth) (t : G.Smooth)
  (he : ∀ x, V.ρ (e x) = change (G := H) s h (U.ρ x))

include he t in
theorem kernel_up {x : R} (hx : x ∈ π.frobeniusTwist.kernelFixed U) :
    e x ∈ (π.scalarExtension L).frobeniusTwist.kernelFixed V := by
  intro D _ _ p g hg
  let : Algebra K D := Algebra.compHom D (algebraMap K L)
  let : IsScalarTower K L D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change h.point (V.point p g) x = h.point p x
  rw [change_point s h he]
  exact hx D (h.point p) _ (kernel_point s t hg)

include he t in
theorem range_of_scalar {M N : Type} [CommRing M] [Algebra K M] [CommRing N] [Algebra L N]
    {i : M →+* N} (b : Scalar.Extends K L i) {f : M →ₐ[K] R} {g : N →ₐ[L] S}
    (hc : ∀ x, g (i x) = e (f x)) (hf : f.range ≤ π.frobeniusTwist.kernelFixed U)
    (hg : g.range = (π.scalarExtension L).frobeniusTwist.kernelFixed V) :
    f.range = π.frobeniusTwist.kernelFixed U := by
  refine le_antisymm hf fun x hx => ?_
  have hv := kernel_up h s t he hx
  rw [← hg] at hv
  obtain ⟨y,hy⟩ := hv
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  change g y = e x at hy
  refine ⟨b.part p y,?_⟩
  change f (b.part p y) = x
  rw [← b.part_natural h f g hc,hy,h.part_apply,hp,one_smul]

end
end PhaseTwo.HeightIsogeny
