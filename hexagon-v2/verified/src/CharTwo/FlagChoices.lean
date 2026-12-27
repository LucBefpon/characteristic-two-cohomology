import CharTwo.FlagComparison
import CharTwo.FlagChamber

/-!
# Constructing all the indexing data from an arbitrary flag

The nonzero tangent weights of the positive Borel are finite. Each
has an integral normalizer reflection. A positive functional permits
the highest-root recursion, and normalizer conjugacy supplies the
longest element. No classification or isogeny restriction is used.
-/
namespace CharTwo
open AffineGroup AffineGroup.Flag
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}

namespace AffineGroup.Flag
variable (F : G.Flag)

theorem positive_set : ∃ R : Finset F.P, ∀ a, a ∈ R ↔ F.PositiveRoot a := by
  classical
  refine ⟨F.T.adSupport.filter F.PositiveRoot,fun a => ?_⟩
  rw [Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,v,_,hn,hw⟩
  exact F.T.weight_mem hw hn

theorem data_exists (red : G.Reductive) : Nonempty F.Data := by
  classical
  let := red.domain
  obtain ⟨V,_,_,π,D,H⟩ := G.lineOrbit_exists
  obtain ⟨l,hpos⟩ := H.strict_height red.smooth F
  obtain ⟨R,hR⟩ := F.positive_set
  have ht := F.T.structureCriteria red F.maximal
  have hy (a : F.P) : ∃ y : F.Y, a ∈ R → F.Coroot a y := by
    by_cases ha : a ∈ R
    · obtain ⟨hn,v,_,hv,hw⟩ := (hR a).mp ha
      obtain ⟨y,he⟩ := coroot_exists red ht.self hn hw hv
      exact ⟨y,fun _ => he⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose Y hY using hy
  obtain ⟨C,hC⟩ := Lattice.cascade_exists (S := R) (Y := Y) l
    (fun a ha => hpos _ ((hR a).mp ha))
    (fun a ha => by rw [(hY a ha).1];decide)
  obtain ⟨g,hg,he⟩ := ht.conjugacy _ _ F.positive F.negative F.torus_plus F.torus_minus
  obtain ⟨w,hw,_⟩ := F.normalizer_action hg
  exact ⟨R,hR,Y,hY,w,⟨g,he,hw⟩,C,hC⟩

include F in
theorem theoremAAt (red : G.Reductive) : G.TheoremAAt red.smooth := by
  obtain ⟨d⟩ := F.data_exists red
  exact (d.both red).1

end AffineGroup.Flag

def FlagExistence : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] {A : Type} [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (G : AffineGroup K A), G.Reductive → Nonempty G.Flag

theorem choices_of_flags (h : FlagExistence) : RootDataExistence :=
  fun K _ _ _ _ _ _ _ G red => ⟨h K G red,fun F => F.data_exists red⟩

theorem theoremA_of_flags (h : FlagExistence) : TheoremA :=
  theoremA_of_choices (choices_of_flags h)

end
end CharTwo

