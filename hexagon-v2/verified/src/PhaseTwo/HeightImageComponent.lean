import PhaseTwo.HeightLeviWeight
import CharTwo.SymbolIndexComponent

/-! # A height equality forces support on entire retained components -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}


/-- On each component with some nonzero pairing, every ambient positive
root must belong to the subgroup root system up to sign. -/
def Retained (d : F.Data) (u : P.Data) (e : F.P ≃ₗ[ℤ] P.P) (a : F.P) : Prop :=
  ∀ b ∈ u.roots, Lattice.pair (e a) (u.coroot b) ≠ 0 →
    u.component u.roots b ⊆ d.roots.image (imageRoot u e)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive) (hi : ι.ClosedImmersion) (h : Matches ι e)
    (d : F.Data) (u : P.Data)

include redH redG h
theorem reflect_equal {a i : F.P} (ha : absolute d a = absolute u (e a)) (hi : i ∈ d.roots) :
    absolute d (d.rootReflection i a) = absolute u (e (d.rootReflection i a)) := by
  let r := LinearEquiv.ofInvolutive (d.rootReflection i)
    (fun b => DFunLike.congr_fun (d.reflection_involution i hi) b)
  obtain ⟨z,hz⟩ := d.reflection_normalizes i hi
  have hr : F.Implements z r.toLinearMap := hz
  have he := absolute_invariant redG u (h.push hr) (e a)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,LinearEquiv.trans_apply] at he
  exact (absolute_invariant redH d hr a).trans (ha.trans he.symm)

include hi

/-- Starting at any omitted root, vanishing propagates across each edge
of the nonorthogonality graph by a reflection in the retained root. -/
theorem propagate {a : F.P} (ha : absolute d a = absolute u (e a))
    {b c : P.P} (hb : b ∈ outside d u e) (hbc : u.Linked u.roots b c) :
    Lattice.pair (e a) (u.coroot c) = 0 := by
  induction hbc generalizing a with
  | refl => exact (absolute_equal redH redG hi h d u a).mp ha _ hb
  | @step b' c prev hc edge ih =>
    by_cases hc' : c ∈ d.roots.image (imageRoot u e)
    · obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hc'
      have h0 := ih ha
      have h1 := ih (reflect_equal redH redG h d u ha hi')
      have hn : Lattice.pair (e i) (u.coroot b') ≠ 0 := by
        intro he
        apply edge
        apply (u.pair_zero_iff prev.right hc).mpr
        unfold imageRoot
        split
        · exact he
        rw [neg_pair,he,neg_zero]
      rw [reflection_apply,map_sub,map_smul,sub_pair,smul_pair,h0,zero_sub,
        neg_eq_zero,mul_eq_zero] at h1
      apply abs_eq_zero.mp
      rw [abs_pair redG hi h d u hi',h1.resolve_right hn,abs_zero]
    exact (absolute_equal redH redG hi h d u a).mp ha c (Finset.mem_sdiff.mpr ⟨hc,hc'⟩)

theorem retained_iff (a : F.P) :
    Retained d u e a ↔ absolute d a = absolute u (e a) := by
  constructor
  · intro ha
    apply (absolute_equal redH redG hi h d u a).mpr
    intro b hb
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hb
    exact Classical.byContradiction fun hn => h₂ (ha b h₁ hn (u.component_self h₁))
  intro ha b _ hn c hc
  by_contra hnc
  have hl := mem_component.mp hc
  exact hn (propagate redH redG hi h d u ha (Finset.mem_sdiff.mpr ⟨hl.right,hnc⟩)
    (hl.symm (u.index_geometry redG).1.subsystem))

theorem retained_height (a : F.P) :
    d.height a = absolute u (e a) ↔ d.Dominant a ∧ Retained d u e a := by
  rw [retained_iff redH redG hi h d u,← absolute_eq_iff]
  have h₁ := le_absolute d a
  have h₂ := absolute_le redH redG hi h d u a
  omega


end
end PhaseTwo.HeightImage
