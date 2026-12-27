import Char2AtlasContinuity
import Char2AtlasProductPoints

/-!
Reconstruct the action on points from local extension of the generic
coaction. Neither the group laws on Y nor continuity nor a choice of
compatible translated charts is required as a hypothesis.
-/
namespace Char2Atlas
open CharTwo CharTwo.AffineGroup
open PhaseTwo.ManuscriptEmbedding (translate)
open PhaseTwo.ManuscriptEmbedding.ChartModel (translate_mul translate_one)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K E Y ι A R : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {X : G.AlgebraAction R}
    {L : Y → Subalgebra K E} {T : ι → Subalgebra K E}
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    [∀ y, IsLocalRing (L y)] [PreirreducibleSpace Y] [∀ i, IsFractionRing (T i) E]
    {c : ∀ i, Affine L (T i)}

theorem Action.unique (α β : Action X L) (sep : ClosedDiagonal c)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain) : α = β := by
  have he : α.move = β.move := by
    funext g y
    apply sep.unique_center cover (j := (L y).val.toRingHom) (φ := (translate X E g).toRingHom)
      Subtype.val_injective
    · exact ⟨(α.stalkEquiv g y).toAlgHom, inferInstance, fun _ => rfl⟩
    · exact ⟨(β.stalkEquiv g y).toAlgHom, inferInstance, fun _ => rfl⟩
  cases α
  cases β
  congr

theorem action_of_centers [∀ i, Algebra.FiniteType K (T i)] (sep : ClosedDiagonal c)
    (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (points : ∀ g : G.Point K, ∀ y : Y, ∃ z, Center L (L y).val.toRingHom
      (translate X E g).toRingHom z) : Nonempty (Action X L) := by
  choose f hf using points
  have h1 (y : Y) : f 1 y = y := by
    have h := hf 1 y
    rw [show (translate X E 1).toRingHom = RingHom.id E from
      RingHom.ext fun _ => translate_one _] at h
    exact sep.unique_center cover (j := (L y).val.toRingHom) Subtype.val_injective
      h (Center.self L y)
  have hm (g h : G.Point K) (y : Y) : f (g * h) y = f h (f g y) := by
    have e := hf (g * h) y
    rw [show (translate X E (g * h)).toRingHom = (translate X E g).toRingHom.comp
      (translate X E h).toRingHom from RingHom.ext fun x => translate_mul _ _ x] at e
    exact sep.unique_center cover (j := (L y).val.toRingHom) Subtype.val_injective e
      ((hf g y).comp (hf h (f g y)))
  have hp (g : G.Point K) (y : Y) (z : E) (hz : z ∈ L (f g y)) : translate X E g z ∈ L y := by
    obtain ⟨u, _, e⟩ := hf g y
    have h : (u ⟨z, hz⟩ : E) = translate X E g z := e _
    exact h ▸ (u ⟨z, hz⟩).property
  refine ⟨⟨f, fun g => continuous_of_regular sep cover ?_, h1, hm, hp⟩⟩
  intro z
  have he : {x | z ∈ L (f g x)} = {x | translate X E g z ∈ L x} := by
    apply Set.ext
    intro x
    refine ⟨hp g x z, fun h => ?_⟩
    have h' := hp g⁻¹ (f g x) (translate X E g z) (by rw [← hm, mul_inv_cancel, h1]; exact h)
    rw [← translate_mul, inv_mul_cancel, translate_one] at h'
    exact h'
  rw [he]
  exact isOpen_regular cover _

theorem action_of_product [IsDomain (E ⊗[K] A)] [∀ i, Algebra.FiniteType K (T i)]
    (sep : ClosedDiagonal c) (cover : ∀ y, ∃ i, y ∈ (c i).domain)
    (ext : ∀ i, Product.Extends X L (T i)) : Nonempty (Action X L) := by
  apply action_of_centers sep cover
  intro g y
  obtain ⟨i, p, rfl⟩ := cover y
  obtain ⟨z, hz⟩ := ext i (Product.over p g)
  exact ⟨z, Product.evaluate (c i) p g hz⟩

end
end Char2Atlas
