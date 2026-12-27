import PhaseTwo.HeightImageField
import PhaseTwo.HeightEven
import PhaseTwo.FrobeniusActionRings

/-! # Restriction on associated graded algebras for a proper Levi in irreducible type -/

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

open HeightField FrobeniusAction
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction R} {Y : H.AlgebraAction S} {π : R →ₐ[K] S}

variable {U : Increasing K R} {V : Increasing K S}

/-- On the associated graded algebra the map factors through projection to height zero. -/
def OnlyZero (p : U.Preserves V π) : Prop :=
  ∀ z, p.grMap (U.component 0 z) = p.grMap z

theorem onlyZero_of_drop (p : U.Preserves V π)
    (hd : ∀ m : ℤ, m ≠ 0 → ∀ x ∈ U.space m, π x ∈ V.space (m-1)) : OnlyZero p := by
  intro z
  induction z using U.induction with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | hom m x =>
    by_cases hm : m = 0
    · subst m
      rw [U.component_term]
    rw [U.component_other (Ne.symm hm),map_zero,p.grMap_term,eq_comm,V.term_zero_iff]
    exact hd m hm x.val x.property

theorem grade_zero {p : U.Preserves V π} (h : OnlyZero p)
    {m : ℤ} (hm : m ≠ 0) {z : U.Gr} (hz : z ∈ U.grade m) : p.grMap z = 0 := by
  obtain ⟨x,rfl⟩ := hz
  rw [← h,U.component_other (Ne.symm hm),map_zero]

theorem range_zero {p : U.Preserves V π} (h : OnlyZero p) :
    (p.grMap.range : Set V.Gr) = p.grMap '' (U.grade 0 : Set U.Gr) := by
  refine Set.Subset.antisymm ?_ (fun _ ⟨x,_,hx⟩ => ⟨x,hx⟩)
  rintro _ ⟨x,rfl⟩
  refine ⟨U.component 0 x,?_,h x⟩
  induction x using U.induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | hom m a =>
    by_cases he : 0 = m
    · subst m
      rw [U.component_term]
      exact ⟨a,rfl⟩
    rw [U.component_other he]
    exact Submodule.zero_mem _

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (redH : H.Reductive) (redG : G.Reductive)
    (hι : IsLevi (ι.scalarExtension (AlgebraicClosure K)))
    (hp : ¬ Function.Injective ι.pull) (hir : AbsolutelyIrreducible G)

include hp hir

theorem irreducible (hπ : Y.Over X ι π) : OnlyZero (preserves redH redG hι hπ) :=
  onlyZero_of_drop _ fun _ hm _ => drop_field redH redG hι hp hir hπ hm

/-- The same factorization holds after dividing the even height indices by two. -/
theorem irreducible_half {Z : H.frobeniusTwist.AlgebraAction S}
    (hz : Y.Over Z H.relativeFrobenius (AlgHom.id K S)) (hπ : Y.Over X ι π) :
    OnlyZero (half_preserves (preserves redH redG hι hπ)) := by
  apply onlyZero_of_drop
  intro m hm x hx
  rw [half_space,← even_height redH hz,show 2*(m-1)+1 = 2*m-1 by omega]
  exact drop_field redH redG hι hp hir hπ (by omega) hx

theorem graded_Ext : OnlyZero (half_preserves (pullExt redH redG hι)) :=
  irreducible_half redH redG hι hp hir (derived_factor redH.smooth) ι.ext_over

theorem graded_H : OnlyZero (half_preserves (pullH redH redG hι)) :=
  irreducible_half redH redG hι hp hir (bar_factor redH.smooth) ι.cup_over

theorem graded_T : OnlyZero (half_preserves (pullT redH redG hι)) :=
  irreducible_half redH redG hι hp hir (tate_factor redH.smooth) ι.tate_over


end
end PhaseTwo.HeightImage
