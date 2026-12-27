import PhaseTwo.OrbitFieldSplitAbove
import PhaseTwo.OrbitFieldSplitRational
import PhaseTwo.HeightScalarTower
import PhaseTwo.KernelFieldGeneric

/-! # One splitting for orbit ideals witnessed over unrelated extensions -/

namespace PhaseTwo.OrbitFieldSplit
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {K A B L C : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CommRing B] [Algebra K B] [CommRing C] [Algebra L C]
    {j : B →+* C} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    {S : ↥X.lieInvariants →+ ↥X.lieInvariants}
open HeightField

theorem orbit_stable {R : Type} [CommRing R] [Algebra K R]
    {H : AffineGroup K R} (f : H.Hom G) (p : B →ₐ[K] K)
    (g : H.Point K) (x : B) (hx : X.orbitAt p x = 0) :
    X.orbitAt p ((X.alongHom f).act g x) = 0 := by
  have he : (X.alongHom f).act g = X.act (f.point g) := by
    rw [AlgebraAction.act,AlgebraAction.act,alongHom_point]
    rfl
  rw [he,orbitAt_act,hx,map_zero]

variable [CharP K 2] [Algebra.FiniteType K A]
    {E D : Type} [Field E] [Algebra K E] [CommRing D] [Algebra E D]
    {k : B →+* D} {Z : (G.extendField E).AlgebraAction D}

theorem Simultaneous.test_above (h : Simultaneous X j Y S)
    (M : Type) [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [Algebra E M] [IsScalarTower K E M] (s : G.Smooth)
    (w : Scalar.Extends K E k) (hw : FieldTest.Compatible w X Z)
    {I : Ideal B} (hI : IsGeometric k Z I) (x : X.lieInvariants)
    (hx : x.val ∈ I) : (S x).val ∈ I := by
  obtain ⟨q,hq⟩ := hI
  let v := Scalar.Extends.original E M D
  let W := action M Z
  have hv : FieldTest.Compatible v Z W :=
    fun _ _ _ _ _ => v.point_of_coaction _ _ (action_scalar M Z)
  let t := (Algebra.TensorProduct.includeRight (R := E) (A := M) (B := D)).toRingHom
  let m := FieldTest.lift v ((Algebra.ofId E M).comp q)
  have he : I.map (t.comp k) = RingHom.ker (W.orbitAt m).toRingHom := by
    rw [← Ideal.map_map,hq]
    exact OrbitField.ideal_base v hv q
  let := charP_of_injective_algebraMap (algebraMap K M).injective 2
  let := Smooth.reduced (G := (G.extendField E).extendField M)
    (Smooth.extendField (G := G.extendField E) M (Smooth.extendField (G := G) E s))
  refine Simultaneous.above (compose w v) h (compose_action w v
    (w.coaction_of_point X Z hw) (action_scalar M Z)) ?_ ?_ x hx
  · rw [he]
    rintro b ⟨n,hn⟩
    change W.orbitAt m (b ^ n) = 0 at hn
    rw [map_pow] at hn
    exact IsNilpotent.eq_zero ⟨n,hn⟩
  rw [he]
  exact fun g b hb => orbit_stable (G.towerIso E M).hom m g b hb

/-- The field witnessing the orbit may be arbitrary, independent of the
field used to construct S. A common overfield is used only in the proof. -/
theorem Simultaneous.test (h : Simultaneous X j Y S) (s : G.Smooth)
    (w : Scalar.Extends K E k) (hw : FieldTest.Compatible w X Z)
    {I : Ideal B} (hI : IsGeometric k Z I) (x : X.lieInvariants)
    (hx : x.val ∈ I) : (S x).val ∈ I := by
  obtain ⟨M,hM,hK,a,b,_⟩ := KernelField.common_field (Algebra.ofId K L) (Algebra.ofId K E)
    (algebraMap K L).injective (algebraMap K E).injective
  let : Algebra L M := a.toRingHom.toAlgebra
  let : Algebra E M := b.toRingHom.toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun c => (b.commutes c).symm
  exact h.test_above M s w hw hI x hx
end
end PhaseTwo.OrbitFieldSplit
