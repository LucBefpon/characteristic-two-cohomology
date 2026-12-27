import PhaseTwo.DerivedCoverGroundCriterion

/-!
# Perfectness of the derived group and of its central covers
-/
namespace PhaseTwo.DerivedCover
noncomputable section
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A I : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A}

open _root_.PhaseTwo.Rep

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {Y : AffineGroup K B} {Z : AffineGroup K C}

open scoped commutatorElement
open _root_.PhaseTwo.Derived

variable {M N : Type} [Group M] [Group N]

theorem perfect_image (f : M →* N) (hi : Function.Injective f)
    (hr : f.range = _root_.commutator N) (hc : f.range ⊔ Subgroup.center N = ⊤) :
    _root_.commutator M = ⊤ := by
  apply top_unique
  intro x _
  have h : _root_.commutator N ≤ (_root_.commutator M).map f := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    obtain ⟨_,⟨u,rfl⟩,c,hc',rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show a ∈ f.range ⊔ Subgroup.center N by rw [hc]; exact Subgroup.mem_top _)
    obtain ⟨_,⟨v,rfl⟩,d,hd,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
      (show b ∈ f.range ⊔ Subgroup.center N by rw [hc]; exact Subgroup.mem_top _)
    rw [commutator_shift hd,← commutatorElement_inv,commutator_shift hc',commutatorElement_inv]
    exact ⟨⁅u,v⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
      map_commutatorElement f u v⟩
  obtain ⟨y,hy,he⟩ := h (show f x ∈ _root_.commutator N by rw [← hr]; exact ⟨x,rfl⟩)
  exact hi he ▸ hy

theorem perfect_quotient (f : M →* N) (hs : Function.Surjective f)
    (hp : _root_.commutator M = ⊤) : _root_.commutator N = ⊤ := by
  have h : (_root_.commutator M).map f = _root_.commutator N := by
    change Subgroup.map f ⁅(⊤ : Subgroup M),⊤⁆ = _
    rw [Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr hs]
    rfl
  rw [← h,hp,Subgroup.map_top,MonoidHom.range_eq_top.mpr hs]

theorem perfect_lift (f : M →* N) (hs : Function.Surjective f)
    (hf : Finite f.ker) (hn : NoFiniteImage M) (hp : _root_.commutator N = ⊤) :
    _root_.commutator M = ⊤ := by
  let H := _root_.commutator M
  have h : H.map f = ⊤ := by
    change Subgroup.map f ⁅(⊤ : Subgroup M),⊤⁆ = _
    rw [Subgroup.map_commutator,Subgroup.map_top,MonoidHom.range_eq_top.mpr hs]
    exact hp
  let p : f.ker → M ⧸ H := fun x => QuotientGroup.mk x.val
  have he : Function.Surjective p := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨u,hu,he⟩ := (show f x ∈ H.map f by rw [h]; exact Subgroup.mem_top _)
    exact ⟨⟨x*u⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]⟩,
      QuotientGroup.mk_mul_of_mem _ (H.inv_mem hu)⟩
  let := Finite.of_surjective _ he
  exact Cover.no_finite_index hn H

variable [CharP K 2] [IsAlgClosed K]

theorem hull_perfect [Algebra.FiniteType K A] (red : G.Reductive) :
    _root_.commutator ((Hull.scheme (_root_.commutator (G.Point K))).Point K) = ⊤ :=
  perfect_image _ (Hull.point_inj _) (derived_range red) (derived_center red)

theorem commutator_perfect [Algebra.FiniteType K A] (red : G.Reductive) :
    _root_.commutator ((Commutator.group red).Point K) = ⊤ := by
  obtain ⟨e,_⟩ := hull_iso red
  exact perfect_quotient _ (Commutator.iso_points e K).surjective (hull_perfect red)

theorem isogeny_perfect [Algebra.FiniteType K B] {π : Y.Hom G}
    (redY : Y.Reductive) (h : CentralIsogeny π) (hp : _root_.commutator (G.Point K) = ⊤) :
    _root_.commutator (Y.Point K) = ⊤ :=
  perfect_lift _ h.point_surjective h.ker_finite (Cover.no_finite redY) hp

end
end PhaseTwo.DerivedCover

