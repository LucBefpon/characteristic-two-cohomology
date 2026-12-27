import Char2AtlasUnique

/-!
An open identification by points and local rings in the same function
field induces a natural isomorphism of all the section rings.
-/
namespace Char2Atlas
open TopologicalSpace
noncomputable section
set_option autoImplicit false

variable {K E Y Z : Type} [Field K] [Field E] [Algebra K E]
    [TopologicalSpace Y] [TopologicalSpace Z] {L : Y → Subalgebra K E}
    {M : Z → Subalgebra K E} {O U V : Opens Y} {D : E →+ E} {e : ℕ}

structure Identification (L : Y → Subalgebra K E) (M : Z → Subalgebra K E) (O : Opens Y) where
  pt : O → Z
  emb : Topology.IsOpenEmbedding pt
  rings : ∀ x : O, L x.val = M (pt x)

namespace Identification
variable (o : Identification L M O)

def image (_i : U ≤ O) : Opens Z :=
  ⟨o.pt '' (Subtype.val ⁻¹' (U : Set Y)), o.emb.isOpenMap _ (U.isOpen.preimage continuous_subtype_val)⟩

theorem mono (i : U ≤ O) (j : V ≤ U) : o.image (j.trans i) ≤ o.image i :=
  Set.image_mono (Set.preimage_mono j)

def param (i : U ≤ O) : U ≃ o.image i :=
  Equiv.ofBijective (fun x : U => (⟨o.pt (Opens.inclusion i x), Opens.inclusion i x,
    x.property, rfl⟩ : o.image i)) (by
      refine ⟨fun _ _ h => Subtype.ext (congrArg (fun a : O => a.val) (o.emb.injective
        (congrArg Subtype.val h))), ?_⟩
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x.val, hx⟩, rfl⟩)

theorem param_rings (i : U ≤ O) (x : U) : L x.val = M (o.param i x).val :=
  o.rings (Opens.inclusion i x)

/-- Transport the condition on sections in both directions. -/
theorem admitted_iff (i : U ≤ O) (f : o.image i → E) :
    f ∈ sections M (o.image i) ↔ (fun x => f (o.param i x)) ∈ sections L U := by
  refine ⟨fun ⟨hl, hm⟩ => ⟨?_, fun x => by
    change f (o.param i x) ∈ L x.val
    rw [o.param_rings i x]
    exact hm (o.param i x)⟩,
    fun ⟨hl, hm⟩ => ⟨?_, ?_⟩⟩
  · intro x
    obtain ⟨W, hw, _, he⟩ := hl (o.param i x)
    let V : Opens Y := ⟨Subtype.val '' (o.pt ⁻¹' (W : Set Z)),
      O.isOpenEmbedding'.isOpenMap _ (W.isOpen.preimage o.emb.continuous)⟩
    refine ⟨U ⊓ V, ⟨x.property, Opens.inclusion i x, hw, rfl⟩, inf_le_left, ?_⟩
    rintro y ⟨_, a, ha, hay⟩
    apply he
    change o.pt (Opens.inclusion i y) ∈ W
    rwa [show Opens.inclusion i y = a from Subtype.ext hay.symm]
  · intro x
    obtain ⟨y, rfl⟩ := (o.param i).surjective x
    obtain ⟨V, hv, j, he⟩ := hl y
    refine ⟨o.image (j.trans i), ⟨Opens.inclusion i y, hv, rfl⟩, o.mono i j, ?_⟩
    rintro x ⟨a, ha, hax⟩
    have eq : o.param i ⟨a.val, j ha⟩ = x := Subtype.ext hax
    rw [← eq]
    exact he _ ha
  · intro x
    obtain ⟨y, rfl⟩ := (o.param i).surjective x
    change f (o.param i y) ∈ M (o.param i y).val
    rw [← o.param_rings]
    exact hm y

def pull (i : U ≤ O) : Sec M (o.image i) ≃ₐ[K] Sec L U where
  toFun s := ⟨fun x => s.val (o.param i x), (o.admitted_iff i _).mp s.property⟩
  invFun s := ⟨fun x => s.val ((o.param i).symm x), (o.admitted_iff i _).mpr (by
    simp only [Equiv.symm_apply_apply]
    exact s.property)⟩
  left_inv s := sec_ext fun x => congrArg s.val ((o.param i).apply_symm_apply x)
  right_inv s := sec_ext fun x => congrArg s.val ((o.param i).symm_apply_apply x)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem pull_apply (i : U ≤ O) (s : Sec M (o.image i)) (x : U) :
    (o.pull i s).val x = s.val (o.param i x) := rfl

theorem natural (i : U ≤ O) (j : V ≤ U) (s : Sec M (o.image i)) :
    restrict j (o.pull i s) = o.pull (j.trans i) (restrict (o.mono i j) s) := rfl

def Intertwines (σ : Operator L e) (τ : Operator M e) : Prop :=
  ∀ (U : Opens Y) (i : U ≤ O) (s : Sec M (o.image i)),
    σ.app U (o.pull i s) = o.pull i (τ.app (o.image i) s)

theorem intertwines {σ : Operator L e} {τ : Operator M e}
    (hσ : ∀ U (s : Sec L U) (x : U), (σ.app U s).val x = D (s.val x))
    (hτ : ∀ U (s : Sec M U) (x : U), (τ.app U s).val x = D (s.val x)) :
    o.Intertwines σ τ := by
  intro U i s
  exact sec_ext fun x => (hσ _ _ x).trans (hτ _ s (o.param i x)).symm

theorem unique [PreirreducibleSpace Y] (ho : (O : Set Y).Nonempty)
    {σ σ' : Operator L e} {τ : Operator M e}
    (h : o.Intertwines σ τ) (h' : o.Intertwines σ' τ) : σ = σ' := by
  have he : σ.app = σ'.app := by
    funext U
    apply AddMonoidHom.ext
    intro s
    apply dense_ext ho
    intro x hx
    let j : U ⊓ O ≤ U := inf_le_left
    let i : U ⊓ O ≤ O := inf_le_right
    obtain ⟨t, ht⟩ := (o.pull i).surjective (restrict j s)
    have eq : restrict j (σ.app U s) = restrict j (σ'.app U s) := by
      rw [σ.natural, σ'.natural, ← ht, h, h']
    exact congrArg (fun u : Sec L (U ⊓ O) => u.val ⟨_, x.property, hx⟩) eq
  cases σ
  cases σ'
  congr

end Identification
end
end Char2Atlas
