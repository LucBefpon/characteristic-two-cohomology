import PhaseTwo.OrbitFieldComparison

/-! # Orbit equality tested in a tower of fields -/
namespace PhaseTwo.OrbitField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 840000
open Orbit HeightField
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CommRing B] [Algebra K B]
variable {L C : Type} [Field L] [Algebra K L] [CommRing C] [Algebra L C]
    {j : B →+* C} (h : Scalar.Extends K L j)
variable {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction C}
    (hx : FieldTest.Compatible h X Y)
variable {E D U : Type} [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    [CommRing D] [Algebra E D] [CommRing U] [Algebra L U]
    {i : B →+* D} {k : D →+* U} (v : Scalar.Extends K E i) (w : Scalar.Extends E L k)
    {T : (G.extendField E).AlgebraAction D}
    {Z : ((G.extendField E).extendField L).AlgebraAction U}
    (ht : FieldTest.Compatible v X T) (hz : FieldTest.Compatible w T Z)
    {p : C →ₐ[L] L} {q : U →ₐ[L] L} (hp : ∀ b, p (j b) = q (k (i b)))

theorem compose_compatible (ht : FieldTest.Compatible v X T) (hz : FieldTest.Compatible w T Z) :
    FieldTest.Compatible (compose v w) X (Z.alongHom (G.towerIso E L).hom) :=
  fun _ _ _ _ _ => (compose v w).point_of_coaction _ _ (compose_action v w
    (v.coaction_of_point X T ht) (w.coaction_of_point T Z hz))

include hx ht hz hp in
theorem ideal_tower (I : Ideal B) :
    I.map j = ideal Y p ↔ (I.map i).map k = ideal Z q := by
  rw [orbit_ideal_models h hx (compose v w) (compose_compatible v w ht hz) hp,
    Ideal.map_map,along_ideal]

end
end PhaseTwo.OrbitField
