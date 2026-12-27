import CharTwo.SymbolInducedOrder
import CharTwo.SymbolDominance

/-!
# Existence and uniqueness of normalized sections

A nonzero regular function satisfying the right Borel law yields an
upper-fixed section of value one. Its left character is the required
character and is dominant. Thus no choice of normalization or highest
line is an additional hypothesis on the ordinary section spaces.
-/
namespace CharTwo.AffineGroup.Flag.Data
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {i j : F.P} {x : A} (B : BigCell d.weights)

include B in
theorem inducedSpace_level (h : d.ContractsBoth) (i : F.P) :
    d.inducedSpace i ≤ d.regular_split.level (d.height i) := by
  apply d.regular_split.level_maximal (d.inducedSpace_stable i)
  intro x hx j hj
  by_contra hn
  have hm := d.regular_split.proj_mem (S := d.inducedSpace i)
    (fun t _ => d.inducedSpace_stable i t) hx j
  exact hj.not_ge (inducedSpace_height B h hm (d.regular_split.weight_proj _ _) hn)

include B in
theorem inducedSpace_nonzero_iff : d.inducedSpace i ≠ ⊥ ↔ G.Induced d.weights i ≠ ⊥ := by
  constructor
  · intro hn hz
    apply hn
    apply eq_bot_iff.mpr
    intro x hx
    have he := d.mem_inducedSpace.mp hx
    rw [hz,Submodule.mem_bot] at he
    exact B.regular_injective (he.trans (map_zero _).symm)
  · intro hn hz
    apply hn
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨a,ha⟩ := hy.1
    have ha' : a ∈ d.inducedSpace i := d.mem_inducedSpace.mpr (ha.symm ▸ hy)
    rw [hz,Submodule.mem_bot] at ha'
    rw [← ha,ha',map_zero]
    exact Submodule.zero_mem _

include B in
theorem normal_section (h : d.ContractsBoth) (hn : G.Induced d.weights i ≠ ⊥) :
    Nonempty (NormalSection d.weights i) := by
  obtain ⟨j,x,hx,hne,hh⟩ := d.regular_split.highest B.up (d.inducedSpace_stable i)
    (fun _ hx => d.regular_split.bound (inducedSpace_level B h i hx))
    ((inducedSpace_nonzero_iff B).mpr hn)
  let f : G.Induced d.weights i := ⟨G.regular x,d.mem_inducedSpace.mp hx⟩
  have hf : ∀ u ∈ d.weights.upper, inducedAct d.weights i u f = f := by
    intro u hu
    apply Subtype.ext
    funext g
    exact (G.regular_left x u g).symm.trans (congrFun (congrArg G.regular (hh.2 u hu)) g)
  have h1 : f.val 1 ≠ 0 := by
    intro hz
    have h0 := B.oppositeCell.zero f hf hz
    exact hne (B.regular_injective ((congrArg Subtype.val h0).trans (map_zero _).symm))
  exact ⟨⟨(f.val 1)⁻¹ • f,inv_mul_cancel₀ h1,fun u hu => by rw [map_smul,hf u hu]⟩⟩

include B in
theorem induced_dominant (R : d.RootGroups) (h : d.ContractsBoth)
    (hn : G.Induced d.weights i ≠ ⊥) : d.Dominant i := by
  obtain ⟨s⟩ := normal_section B h hn
  obtain ⟨a,ha⟩ := s.f.property.1
  change G.regular a = s.f.val at ha
  have hi := s.highest B.oppositeCell B.normalizes
  apply R.dominant_regular (x := a)
  · constructor
    · intro t ht
      apply B.regular_injective
      funext g
      rw [G.regular_left,map_smul,ha]
      exact congrArg (fun f : G.Induced d.weights i => f.val g)
        ((d.weights.mem_eig _).mp hi.1 t ht)
    · intro u hu
      apply B.regular_injective
      funext g
      rw [G.regular_left,ha]
      exact congrArg (fun f : G.Induced d.weights i => f.val g) (hi.2 u hu)
  · intro hz
    apply s.nonzero
    apply Subtype.ext
    rw [← ha,hz,map_zero]
    rfl

end
end CharTwo.AffineGroup.Flag.Data
