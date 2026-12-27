import PhaseTwo.SplitFieldUniform
import PhaseTwo.UpperFieldTorusMaximal

/-! # A fixed finite Galois splitting field and a single torus morphism -/
namespace PhaseTwo.UpperField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice HeightConjugate SplitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [CharP K 2] [Algebra.FiniteType K A] {D : Type} [Field D] [Algebra K D] [CharP D 2]
    [IsAlgClosed D] {r : ℕ} {σ : (splitTorus K r).Hom G}
    (red : G.Reductive) (h : SplitMaximal D σ)

omit [CharP K 2] in
include red h in
theorem SplitMaximal.ascent (L : Type) [Field L] [Algebra K L] [Algebra D L]
    [IsScalarTower K D L] [CharP L 2] [IsAlgClosed L] : SplitMaximal L σ := by
  let P := h.flag red
  obtain ⟨d⟩ := P.data_exists (red.extendField D)
  let F := extendedFlag L (red.extendField D) d
  let j := G.towerIso D L
  apply of_geometric_chart (j.reverse.moveFlag F).maximal
  intro t
  rw [Isomorphism.move_τ]
  change TorusPoints L r at t
  change (σ.scalarExtension L).point (parameter K t) = j.inv.point ((scalar_torus L P.T).τ t)
  apply (G.restrictPoint L L).injective
  rw [σ.scalarExtension_point L,UpperField.parameter,MulEquiv.apply_symm_apply,
    ← G.towerIso_point D L (j.inv.point _),j.hom_point,scalar_ground,
    lift_chart (P := P) (h.chart red),scalar_restrict,asSplit_point]

omit [CharP K 2] in
include red h in
theorem SplitMaximal.geometric [Algebra.IsAlgebraic K D]
    (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L] : SplitMaximal L σ := by
  let f : D →ₐ[K] L := IsAlgClosed.lift
  let : Algebra D L := f.toRingHom.toAlgebra
  let : IsScalarTower K D L := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  exact h.ascent red L

theorem fixed_chart (red : G.Reductive) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧ IsGalois K E ∧
      ∃ (n : ℕ) (t : (splitTorus E n).Hom (G.extendField E)),
        ∀ (L : Type) [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L], SplitMaximal L t := by
  obtain ⟨E,hf,hg,n,t,ht⟩ := split_galois (L := AlgebraicClosure K) red
  let := CharP.of_ringHom_of_ne_zero (algebraMap K E) 2 (by decide)
  exact ⟨E,hf,hg,n,t,fun L _ _ _ _ => ht.geometric (red.extendField E) L⟩

end
end PhaseTwo.UpperField
