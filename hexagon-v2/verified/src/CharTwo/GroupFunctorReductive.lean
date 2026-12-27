import CharTwo.GroupFunctorGeometry

/-!
# Reductivity is independent of the chosen representing algebra

The geometric tests use the entire group functor. The point bijections
give homeomorphisms over every field extension, before testing normal
connected subgroups and unipotence.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable {K A B C L R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    [Field L] [Algebra K L]

namespace GroupFunctor
variable {F H J : GroupFunctor K}


private def Conn {X : Type} (c : Set X → Prop) (Z : Set X) : Prop :=
  Z.Nonempty ∧ ∀ U V : Set X, c U → c V →
    Z ⊆ U ∪ V → (Z ∩ U ∩ V) = ∅ → Z ⊆ U ∨ Z ⊆ V

private theorem conn_image {X Y : Type} {c : Set X → Prop} {d : Set Y → Prop}
    (f : X → Y) (hc : ∀ V, d V → c (f ⁻¹' V)) {Z : Set X} (hz : Conn c Z) :
    Conn d (f '' Z) := by
  refine ⟨hz.1.image _,fun U V hu hv hs he => ?_⟩
  have h := hz.2 _ _ (hc U hu) (hc V hv) (fun _ hx => hs ⟨_,hx,rfl⟩)
  apply Or.imp Set.image_subset_iff.mpr Set.image_subset_iff.mpr
  apply h
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,hu⟩,hv⟩
  have ht : f x ∈ (f '' Z) ∩ U ∩ V := ⟨⟨⟨x,hx,rfl⟩,hu⟩,hv⟩
  exact Set.notMem_empty _ (he ▸ ht)

private def Rad {X : Type} [Group X] (c : Set X → Prop) : Prop :=
  ∀ U : Subgroup X, U.Normal → c U → Conn c U →
    (∀ u ∈ U, ∃ n : ℕ, u ^ (2 ^ n : ℕ) = 1) → U = ⊥

private theorem rad_change {X Y : Type} [Group X] [Group Y]
    {c : Set X → Prop} {d : Set Y → Prop} (e : X ≃* Y)
    (hc : ∀ V, d V → c (e ⁻¹' V)) (hd : ∀ U, c U → d (e.symm ⁻¹' U))
    (h : Rad d) : Rad c := by
  intro U hn hu hz hp
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [Subgroup.map_bot]
  apply h _ (hn.map _ e.surjective)
  · change d (e '' (U : Set X))
    rw [Set.image_eq_preimage_of_inverse e.symm_apply_apply e.apply_symm_apply]
    exact hd _ hu
  · exact conn_image e hc hz
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hx'⟩ := hp x hx
  exact ⟨n,by rw [←map_pow,hx',map_one]⟩

namespace Coordinates
variable (P : F.Coordinates A)

theorem closed_inverse_iff (Z : Set (P.groupScheme.Point L)) :
    P.groupScheme.Closed Z ↔ F.Closed ((P.points L).symm ⁻¹' Z) := by
  rw [P.closed_iff]
  exact iff_of_eq (congrArg P.groupScheme.Closed ((P.points L).toEquiv.preimage_symm_preimage Z)).symm

theorem connected_iff (Z : Set (F.obj L)) :
    F.Connected Z ↔ P.groupScheme.Connected (P.points L ⁻¹' Z) := by
  constructor
  · intro h
    have hi := conn_image (c := F.Closed) (d := P.groupScheme.Closed)
      (P.points L).symm (fun V => (P.closed_inverse_iff V).mp) (Z := Z) h
    rwa [Set.image_eq_preimage_of_inverse (P.points L).apply_symm_apply
      (P.points L).symm_apply_apply] at hi
  intro h
  have hi := conn_image (c := P.groupScheme.Closed) (d := F.Closed)
    (P.points L) (fun V => (P.closed_iff V).mp) (Z := P.points L ⁻¹' Z) h
  rwa [Set.image_preimage_eq _ (P.points L).surjective] at hi

theorem reductive_iff : F.Reductive ↔ P.groupScheme.Reductive := by
  constructor
  · intro h
    refine ⟨P.smooth_iff.mp h.smooth,fun L _ _ _ => (P.connected_iff _).mp (h.connected L),?_⟩
    intro L _ _ _
    exact rad_change (c := P.groupScheme.Closed) (d := F.Closed) (P.points L)
      (fun V => (P.closed_iff V).mp) (fun U => (P.closed_inverse_iff U).mp) (h.radical L)
  intro h
  refine ⟨P.smooth_iff.mpr h.smooth,fun L _ _ _ => (P.connected_iff _).mpr (h.connected L),?_⟩
  intro L _ _ _
  exact rad_change (c := F.Closed) (d := P.groupScheme.Closed) (P.points L).symm
    (fun U => (P.closed_inverse_iff U).mp) (fun V => (P.closed_iff V).mp) (h.radical L)

theorem reductive_independent (Q : F.Coordinates B) :
    P.groupScheme.Reductive ↔ Q.groupScheme.Reductive :=
  P.reductive_iff.symm.trans Q.reductive_iff

end Coordinates
end GroupFunctor
end
end CharTwo

