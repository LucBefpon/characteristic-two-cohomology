import PhaseTwo.KernelFixedTest
import PhaseTwo.HeightLeviScalar

/-! # Invariants of an arbitrary scheme kernel under extension of fields -/
namespace PhaseTwo.KernelExact
noncomputable section
open CharTwo CharTwo.AffineGroup
open Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {H : AffineGroup K A} {G : AffineGroup K B} {π : H.Hom G}
  {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
  {X : H.AlgebraAction R} {Y : H.AlgebraAction S}
open HeightField
variable {L D : Type} [Field L] [Algebra K L] [CommRing D] [Algebra L D]
  {e : R →+* D} (h : Scalar.Extends K L e)
  {Z : (H.extendField L).AlgebraAction D}
  (he : ∀ x, Z.ρ (e x) = h.coactionMap A (X.ρ x))

def liftPoint (p : R →ₐ[K] S) : D →ₐ[L] L ⊗[K] S :=
  (Algebra.TensorProduct.map (AlgHom.id L L) p).comp h.equiv.symm.toAlgHom

theorem liftPoint_apply (p : R →ₐ[K] S) (x : R) :
    liftPoint h p (e x) = (1 : L) ⊗ₜ[K] p x := by
  rw [liftPoint,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,← h.equiv_one,
    AlgEquiv.symm_apply_apply,Algebra.TensorProduct.map_tmul]
  rfl

theorem liftPoint_back (p : R →ₐ[K] S) :
    h.point (liftPoint h p) = includeRight.comp p :=
  AlgHom.ext fun x => liftPoint_apply h p x

def liftGroup (L : Type) [Field L] [Algebra K L] (g : H.Point S) :
    (H.extendField L).Point (L ⊗[K] S) :=
  (H.restrictPoint L _).symm (Point.extend includeRight g)

theorem liftGroup_kernel (L : Type) [Field L] [Algebra K L] {g : H.Point S}
    (hg : π.point g = 1) : (π.scalarExtension L).point (liftGroup L g) = 1 := by
  apply (G.restrictPoint L _).injective
  rw [π.scalarExtension_point L,map_one,liftGroup,MulEquiv.apply_symm_apply]
  change Point.extend (includeRight : S →ₐ[K] L ⊗[K] S) (π.point g) = 1
  rw [hg,map_one]

include he

theorem liftPoint_action (p : R →ₐ[K] S) (g : H.Point S) (x : R) :
    Z.point (liftPoint h p) (liftGroup L g) (e x) =
      (1 : L) ⊗ₜ[K] X.point p g x := by
  change h.point (Z.point (liftPoint h p) (liftGroup L g)) x = _
  rw [h.point_of_coaction X Z he,liftPoint_back,liftGroup,
    MulEquiv.apply_symm_apply,← X.point_extend]
  rfl

theorem fixed_part {z : D} (hz : z ∈ (π.scalarExtension L).kernelFixed Z)
    (v : L →ₗ[K] K) : h.part v z ∈ π.kernelFixed X := by
  intro S _ _ p g hg
  let b := Scalar.Extends.original K L S
  have hh : Z.point (liftPoint h p) (liftGroup L g) z = liftPoint h p z :=
    hz _ _ _ (liftGroup_kernel L hg)
  rw [← h.part_natural b (X.point p g) (Z.point (liftPoint h p) (liftGroup L g))
    (liftPoint_action h he p g),hh,h.part_natural b p _ (liftPoint_apply h p)]

theorem fixed_up {x : R} (hx : x ∈ π.kernelFixed X) :
    e x ∈ (π.scalarExtension L).kernelFixed Z := by
  intro C _ _ p g hg
  let : Algebra K C := Algebra.compHom C (algebraMap K L)
  let : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change h.point (Z.point p g) x = h.point p x
  rw [h.point_of_coaction X Z he]
  exact hx C _ _ (by rw [← π.scalarExtension_point L,hg,map_one])

theorem fixed_base (π : H.Hom G) :
    extendSpace h (π.kernelFixed X).toSubmodule = ((π.scalarExtension L).kernelFixed Z).toSubmodule := by
  apply le_antisymm
  · exact (extend_le _ _ _).mpr fun _ hx => fixed_up h he hx
  exact fun z hz => (mem_extendSpace h _ z).mpr (fixed_part h he hz)

end
end PhaseTwo.KernelExact
