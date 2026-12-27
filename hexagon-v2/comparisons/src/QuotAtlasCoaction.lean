import QuotAtlasTensorSections

/-! The right point action is the inverse of the descended left action.
This comparison is made over arbitrary rings, before taking functions. -/
namespace QuotAtlas
open PrimeSpectrum CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R A S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {j : R →ₐ[K] A}
    {J : G.SubgroupEquations} {hc : Covers j (charts j)} {X : G.AlgebraAction R}
    (m : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j)

def rightAction : Morphism (represented K (overGroup G (charts j))) (represented K (charts j)) where
  app p := m.act (second p)⁻¹ (first p)
  nat l p := by
    rw [m.act_nat,map_inv]
    rfl

theorem rightAction_pair (p : Test K (charts j) S) (g : G.Point S) :
    (rightAction m).app (pack p g) = m.act g⁻¹ p := by
  change m.act (second (pack p g))⁻¹ (first (pack p g)) = _
  rw [first_pack,second_pack]

include m hj in
theorem covers_action (p : R →ₐ[K] S) (g : G.Point S) :
    Covers (X.point p g) (charts j) ↔ Covers p (charts j) := by
  have move (t : R →ₐ[K] S) (y : G.Point S) (h : Covers t (charts j)) :
      Covers (X.point t y) (charts j) := by
    have he := action_formula hj m y⁻¹ ⟨t,h⟩
    rw [inv_inv] at he
    rw [←he]
    exact (m.act y⁻¹ ⟨t,h⟩).property
  refine ⟨fun h => ?_,move p g⟩
  have e := move _ g⁻¹ h
  rwa [←X.point_mul,mul_inv_cancel,X.point_one] at e

theorem tensor_action (X : G.AlgebraAction R) (p : R ⊗[K] A →ₐ[K] S) :
    p.comp X.ρ = X.point (p.comp (includeLeft (S := K))) (⟨p.comp includeRight⟩ : G.Point S) := by
  rw [←X.point_universal,X.point_extend]
  rfl

include m hj in
theorem action_preimage_test (p : R ⊗[K] A →ₐ[K] S) :
    Covers (p.comp X.ρ) (charts j) ↔ Covers p (overGroup G (charts j)) := by
  rw [tensor_action,prod_cover]
  exact covers_action m hj _ _

include m hj in
theorem action_preimage :
    comap X.ρ.toRingHom ⁻¹' locus (charts j) = locus (overGroup G (charts j)) := by
  ext q
  obtain ⟨L,_,_,p,hp⟩ := residue_test K q
  exact (locus_field (q := comap X.ρ.toRingHom q) (p.comp X.ρ) (fun a => hp (X.ρ a)) _).trans
    ((action_preimage_test m hj p).trans (locus_field p hp _).symm)

include hj in
theorem action_test (p : Test K (overGroup G (charts j)) S) :
    ((rightAction m).app p).val = p.val.comp X.ρ := by
  change (m.act (second p)⁻¹ (first p)).val = _
  rw [action_formula hj,inv_inv,tensor_action]
  rfl

include hj in
theorem action_coordinates (r : R) :
    onFunctions (rightAction m) (restrictGlobal K (charts j) r) =
      restrictGlobal K (overGroup G (charts j)) (X.ρ r) := by
  apply Subtype.ext
  funext L p
  exact DFunLike.congr_fun (action_test m hj p) r

#print axioms rightAction_pair
#print axioms action_preimage
#print axioms action_test
#print axioms action_coordinates

end
end QuotAtlas
