import Char2AtlasOpenDivisor

/-! Operator restriction through natural identifications of all section rings. -/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y Z : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [TopologicalSpace Z] {L : Y → Subalgebra K E} {M : Z → Subalgebra K E}
    {U V W : Opens Y} {e : ℕ} {D : E →+ E}

namespace Identification
variable (o : Identification L M ⊤)

theorem symm_natural (i : V ≤ U) (s : Sec L U) :
    restrict (o.mono le_top i) ((o.pull le_top).symm s) =
      (o.pull (show V ≤ ⊤ from le_top)).symm (restrict i s) := by
  apply (o.pull (show V ≤ ⊤ from le_top)).injective
  rw [AlgEquiv.apply_symm_apply, ← o.natural le_top i, AlgEquiv.apply_symm_apply]

def transport (τ : Operator M e) : Operator L e where
  app U := (o.pull (show U ≤ ⊤ from le_top)).toAlgHom.toAddMonoidHom.comp
    ((τ.app _).comp (o.pull le_top).symm.toAlgHom.toAddMonoidHom)
  natural := by
    intro U V i s
    change restrict i (o.pull le_top (τ.app _ ((o.pull le_top).symm s))) =
      o.pull le_top (τ.app _ ((o.pull le_top).symm (restrict i s)))
    rw [o.natural, τ.natural, o.symm_natural]
  linear U a b := by
    let m := o.pull (show U ≤ ⊤ from le_top)
    change m (τ.app _ (m.symm (a ^ (2 ^ e) * b))) = a * m (τ.app _ (m.symm b))
    rw [map_mul, map_pow, τ.linear, map_mul, AlgEquiv.apply_symm_apply]

theorem transported (τ : Operator M e) : o.Intertwines (o.transport τ) τ := by
  intro U i s
  change o.pull i (τ.app _ ((o.pull i).symm (o.pull i s))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem transport_values {τ : Operator M e}
    (hv : ∀ V (s : Sec M V) (x : V), (τ.app V s).val x = D (s.val x))
    (U : Opens Y) (s : Sec L U) (x : U) :
    ((o.transport τ).app U s).val x = D (s.val x) := by
  obtain ⟨t, rfl⟩ := (o.pull (show U ≤ ⊤ from le_top)).surjective s
  rw [o.transported]
  exact hv _ _ (o.param _ x)

theorem transport_normalized {τ : Operator M e} (h : τ.Normalized) :
    (o.transport τ).Normalized := by
  intro U
  let m := o.pull (show U ≤ ⊤ from le_top)
  change m (τ.app _ (m.symm 1)) = 1
  rw [map_one, h, map_one]

end Identification

def openId (L : Y → Subalgebra K E) (W : Opens Y) :
    Identification (fun x : W => L x.val) L ⊤ where
  pt x := x.val.val
  emb := W.isOpenEmbedding'.comp (⊤ : Opens W).isOpenEmbedding'
  rings _ := rfl

theorem open_preserves [∀ y, IsLocalRing (L y)] {σ : Operator L 1} {S : Set W}
    (hc : IsClosed S) (h : Preserves σ (ambientClosure S)) :
    Preserves ((openId L W).transport σ) S := by
  let o := openId L W
  intro U s
  let i : U ≤ ⊤ := le_top
  obtain ⟨t, rfl⟩ := (o.pull i).surjective s
  intro hs
  have ht : t ∈ vanishing L (ambientClosure S) (o.image i) := by
    apply mem_vanishing.mpr
    intro x
    obtain ⟨a, rfl⟩ := (o.param i).surjective x
    intro ha
    exact mem_vanishing.mp hs a ((mem_ambientClosure hc a.val).mp ha)
  rw [show (openId L W).transport σ = o.transport σ from rfl, o.transported]
  apply mem_vanishing.mpr
  intro x hx
  exact mem_vanishing.mp (h _ _ ht) (o.param i x) ((mem_ambientClosure hc x.val).mpr hx)

theorem open_representatives (rep : Representatives L) (W : Opens Y) :
    Representatives (fun x : W => L x.val) := by
  intro x a
  obtain ⟨V, hv, s, he⟩ := rep x.val a
  let U : Opens W := ⟨Subtype.val ⁻¹' (V : Set Y), V.isOpen.preimage continuous_subtype_val⟩
  have i : (openId L W).image (show U ≤ ⊤ from le_top) ≤ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  exact ⟨U, hv, (openId L W).pull le_top (restrict i s), he⟩

end
end Char2Atlas
