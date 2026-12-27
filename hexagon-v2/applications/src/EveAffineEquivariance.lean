import EveAffineProduct
import TargetBridgeQuotient

/-!
Converse to OpenProduct.target_test with exactly the released Equivariant
conclusion. The product arrow is constructed, and the inverse image of
the open is supplied by the quotient coaction theorem.
-/
namespace TargetBridge.OpenProduct
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen QuotAtlas
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {U : Set R} {X : G.AlgebraAction R}
    {b : Binary P (Spec K A) M} {a : Hom M P}

/-- Every affine arrow into the tensor open is a packed test. -/
theorem hom_ext_pack {f h : Hom (openSpec K (zariski (overGroup G U))) P}
    (e : ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K U S) (g : G.Point S),
      f.comp (asMap (pack p g)) = h.comp (asMap (pack p g))) : f = h := by
  apply (openSpec.hasCharts K _).hom_ext
  intro S _ _ t
  obtain ⟨q,rfl⟩ := asMap_bijective.2 t
  rw [← pack_parts q]
  exact e _ _

/-- With an invariant open, the released existential square is equivalent
to the equation for the canonical comparison arrow. -/
theorem equivariant_iff_square {i : Hom (openSpec K (zariski U)) P}
    (h : comap X.ρ.toRingHom ⁻¹' locus U = locus (overGroup G U)) :
    Equivariant X b a i ↔ a.comp (comparison G b i) = i.comp (action X h) := by
  constructor
  · rintro ⟨_,k,hl,hr,e⟩
    exact (congrArg (Hom.comp a) (comparison_unique G b i hl hr).symm).trans e
  intro e
  obtain ⟨hl,hr⟩ := comparison_spec G b i
  exact ⟨h,comparison G b i,hl,hr,e⟩

variable {j : R →ₐ[K] A} {J : G.SubgroupEquations} {hc : Covers j (charts j)}
    {i : Hom (openSpec K (zariski (charts j))) P}

/-- The all-algebra test implies equality of actual arrows on the tensor
open. The inverse is the one in the released left-action convention. -/
theorem square_of_tests (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j)
    (ht : ∀ {S : Type} [CommRing S] [Algebra K S]
      (p : Test K (charts j) S) (g : G.Point S),
      a.comp (b.pair (i.comp (asMap p)) (Spec.map g.eval)) =
        i.comp (asMap (m.act g⁻¹ p))) :
    a.comp (comparison G b i) = i.comp (action X (action_preimage m hj)) := by
  apply hom_ext_pack
  intro S _ _ p g
  exact (congrArg (Hom.comp a) (comparison_pack G b i p g)).trans
    ((ht p g).trans (congrArg (Hom.comp i) (inverse_convention m hj p g)).symm)

/-- No chart on M, no product arrow and no invariance proof are inputs.
The statement works in particular for the specified open immersion i. -/
theorem target_test_iff (m : Homogeneous J (parameter G hc))
    (hj : X.Equivariant G.leftRegular j) :
    Equivariant X b a i ↔
      ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K (charts j) S) (g : G.Point S),
        a.comp (b.pair (i.comp (asMap p)) (Spec.map g.eval)) =
          i.comp (asMap (m.act g⁻¹ p)) := by
  constructor
  · intro he S _ _ p g
    exact target_test m hj he p g
  intro ht
  exact (equivariant_iff_square (action_preimage m hj)).mpr (square_of_tests m hj ht)

#print axioms hom_ext_pack
#print axioms equivariant_iff_square
#print axioms square_of_tests
#print axioms target_test_iff

end
end TargetBridge.OpenProduct
