import EveAffineEquivariance

/-!
A second entry point for clients that know only the affine action and an
open. Invariance can be tested on field extensions, but equality of
arrows below is tested on all algebras. No quotient witness is required.
-/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.OrbitOpen QuotAtlas Algebra.TensorProduct
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    {G : AffineGroup K A} {X : G.AlgebraAction R} {U : Set R}

/-- Stability on field extensions is equivalent to the equality of opens.
The reverse inclusion uses the group inverse. -/
theorem OpenProduct.preimage_iff_fields :
    comap X.ρ.toRingHom ⁻¹' locus U = locus (overGroup G U) ↔
    ∀ {S : Type} [Field S] [Algebra K S] (p : Test K U S) (g : G.Point S),
      Covers (X.point p.val g) U := by
  constructor
  · intro h S _ _ p g
    obtain ⟨q,hq,_⟩ := OpenProduct.action_test h p g
    exact hq ▸ q.property
  intro stable
  ext q
  obtain ⟨F,_,_,v,hv⟩ := residue_test K q
  have cond : Covers (v.comp X.ρ) U ↔ Covers v (overGroup G U) := by
    rw [tensor_action,prod_cover]
    let x := v.comp (includeLeft (S := K))
    let g : G.Point F := ⟨v.comp includeRight⟩
    change Covers (X.point x g) U ↔ Covers x U
    refine ⟨fun hx => ?_,fun hx => stable ⟨x,hx⟩ g⟩
    have e : Covers (X.point (X.point x g) g⁻¹) U := stable ⟨_,hx⟩ g⁻¹
    rwa [←X.point_mul,mul_inv_cancel,X.point_one] at e
  exact (locus_field (q := comap X.ρ.toRingHom q) (v.comp X.ρ) (fun r => hv (X.ρ r)) U).trans
    (cond.trans (locus_field v hv _).symm)

/-- Direct converse to Equivariant.tests for an arbitrary family of
principal indices. The test supplies stability, so no invariance hypothesis
or actual product arrow has to be supplied separately. -/
theorem Equivariant.tests_iff {b : Binary P (Spec K A) M} {a : Hom M P}
    {i : Hom (openSpec K (zariski U)) P} :
    Equivariant X b a i ↔
      ∀ {S : Type} [CommRing S] [Algebra K S] (p : Test K U S) (g : G.Point S),
        ∃ q : Test K U S, q.val = X.point p.val g ∧
          a.comp (b.pair (i.comp (asMap p)) (Spec.map g.eval)) = i.comp (asMap q) := by
  constructor
  · intro he S _ _ p g
    exact he.tests p g
  intro ht
  have h : comap X.ρ.toRingHom ⁻¹' locus U = locus (overGroup G U) := by
    apply OpenProduct.preimage_iff_fields.mpr
    intro S _ _ p g
    obtain ⟨q,hq,_⟩ := ht p g
    exact hq ▸ q.property
  apply (OpenProduct.equivariant_iff_square h).mpr
  apply OpenProduct.hom_ext_pack
  intro S _ _ p g
  obtain ⟨q,hq,e⟩ := ht p g
  obtain ⟨t,ht',eq⟩ := OpenProduct.action_test h p g
  have qt : q = t := Subtype.ext (hq.trans ht'.symm)
  rw [qt] at e
  exact (congrArg (Hom.comp a) (OpenProduct.comparison_pack G b i p g)).trans
    (e.trans (congrArg (Hom.comp i) eq).symm)

#print axioms OpenProduct.preimage_iff_fields
#print axioms Equivariant.tests_iff

end
end TargetBridge
