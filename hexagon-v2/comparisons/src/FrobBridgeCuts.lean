import FrobBridgePresentation
import FrobBridgeRestriction
import QuotAtlasStalkIso

/-! Compatibility pulls back along the actual open immersion, including
the restricted diagram between reduced spaces. -/
namespace FrobBridge
open CategoryTheory TopologicalSpace Char2Atlas QuotAtlas Space
noncomputable section
set_option autoImplicit false

variable {K E Q Y X ι : Type} [Field K] [Field E] [Algebra K E] [Field Q] [Algebra K Q]
    [TopologicalSpace Y] [TopologicalSpace X]
    {L : Y → Subalgebra K E} {M : X → Subalgebra K Q}
    [∀ y, IsLocalRing (L y)] [∀ x, IsLocalRing (M x)]
    {Z : Set Y} (r : Representatives L) (s : Representatives M)
    (f : RingedMap L M) (hf : Topology.IsOpenEmbedding f.pt) (hs : StalkIso f)

include r in
theorem cut_ideal {V : Opens Y} (hv : (V : Set Y) ⊆ Set.range f.pt) (t : Sec L V) :
    f.app V t ∈ vanishing M (f.pt ⁻¹' Z) (preimage f.cont V) ↔ t ∈ vanishing L Z V := by
  refine ⟨fun ht => mem_vanishing.mpr ?_,Closed.pull_vanishing f (fun _ h => h) t⟩
  rintro ⟨y,hy⟩ h
  obtain ⟨x,rfl⟩ := hv hy
  obtain ⟨m,_,hm⟩ := f.stalk r x
  have he := mem_vanishing.mp ht ⟨x,hy⟩ h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at he ⊢
  intro hu
  apply he
  rw [←hm]
  exact hu.map m

include r hf hs in
theorem preserves_cut {σ : Operator M 1} {ψ : Operator L 1}
    (he : ∀ V (t : Sec L V), f.app V (ψ.app V t) = σ.app _ (f.app V t))
    (h : Preserves ψ Z) : Preserves σ (f.pt ⁻¹' Z) := by
  intro U
  let V : Opens Y := ⟨f.pt '' (U : Set X),hf.isOpenMap _ U.isOpen⟩
  have hv : (V : Set Y) ⊆ Set.range f.pt := Set.image_subset_range _ _
  have ei : preimage f.cont V = U := SetLike.ext fun _ =>
    Set.ext_iff.mp (Set.preimage_image_eq _ hf.injective) _
  rw [←ei]
  intro t ht
  obtain ⟨u,rfl⟩ := (interior_bijective r hf hs hv).surjective t
  rw [←he]
  exact (cut_ideal r f hv _).mpr (h V _ ((cut_ideal r f hv _).mp ht))

variable [CharP K 2] {P : GivenSheaf K E Y} {T : ι → Subalgebra K E}
    [∀ i, IsFractionRing (T i) E] (a : P.Cover T) [∀ y, IsLocalRing (P.stalks y)]
    {σ : Operator M 1} {ψ : P.FMap} (F : RingedMap P.stalks M)

theorem given_cut (ho : Topology.IsOpenEmbedding F.pt) (hi : StalkIso F)
    (ha : Along (intoSupplied a s F) (operatorEquiv s σ) (givenEquiv a ψ))
    (h : ψ.Stable Z) : Preserves σ (F.pt ⁻¹' Z) := by
  have hm := Along.cancel (f := forgetMap (representatives a.charts a.cover) s F)
    (presentation_lifts a) ha (presentation_along a ψ)
  exact preserves_cut (ψ := a.realize ψ) (representatives a.charts a.cover) F ho hi
    ((along_iff _ _ _).mp hm) ((realize_stable a ψ Z).mpr h)

theorem given_cut_along (hz : IsClosed Z) (ho : Topology.IsOpenEmbedding F.pt)
    (hi : StalkIso F)
    (ha : Along (intoSupplied a s F) (operatorEquiv s σ) (givenEquiv a ψ))
    (h : ψ.Stable Z) :
    let hw := hz.preimage F.cont
    let t := representatives a.charts a.cover
    Along (Closed.restriction t s hz hw F (fun _ hx => hx))
      (Closed.induced s hw (given_cut s a F ho hi ha h))
      (Closed.induced t hz ((realize_stable a ψ Z).mpr h)) := by
  intro hw t
  have hm := Along.cancel (f := forgetMap t s F) (presentation_lifts a) ha (presentation_along a ψ)
  exact Closed.restriction_along t s hz hw F (fun _ hx => hx)
    (Closed.induced_along t hz _) (Closed.induced_along s hw _) hm

#print axioms cut_ideal
#print axioms preserves_cut
#print axioms given_cut
#print axioms given_cut_along

end
end FrobBridge
