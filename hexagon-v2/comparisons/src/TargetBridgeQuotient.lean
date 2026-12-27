import TargetBridgeEquivariance
import QuotAtlasCoaction

/-! The open side of the equivariance square is the descended action of
the given quotient on every affine test, in the correct convention. -/
namespace TargetBridge.OpenProduct
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

variable {K R A S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)}
    (m : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j)

theorem quotient_test (p : Test K (overGroup G (charts j)) S) :
    (action X (action_preimage m hj)).comp (asMap p) = asMap ((rightAction m).app p) :=
  openMap_test _ _ _ _ (QuotAtlas.action_test m hj p).symm

theorem inverse_convention (p : Test K (charts j) S) (g : G.Point S) :
    (action X (action_preimage m hj)).comp (asMap (pack p g)) = asMap (m.act g⁻¹ p) := by
  rw [quotient_test m hj, rightAction_pair]

include hj in
theorem target_test {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D]
    {P : LRS K Y} {M : LRS K D} {b : Binary P (Spec K A) M} {a : Hom M P}
    {i : Hom (openSpec K (zariski (charts j))) P}
    (he : Equivariant X b a i) (p : Test K (charts j) S) (g : G.Point S) :
    a.comp (b.pair (i.comp (asMap p)) (Spec.map g.eval)) = i.comp (asMap (m.act g⁻¹ p)) := by
  obtain ⟨q,hq,e⟩ := he.tests p g
  have h : q = m.act g⁻¹ p := by
    apply Subtype.ext
    rw [hq, action_formula hj, inv_inv]
  rw [e,h]

#print axioms quotient_test
#print axioms inverse_convention
#print axioms target_test

end
end TargetBridge.OpenProduct
