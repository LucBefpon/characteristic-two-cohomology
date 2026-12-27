import PhaseTwo.ManuscriptLateDiagram
import PhaseTwo.ManuscriptLateBlocksReduced
import PhaseTwo.ManuscriptLateNonreduced

/-! # Theorem 12.6, exclusion of every component outside the row bound

A component of a reduced simply connected example would itself give
a reduced simply connected example for the corresponding Cartan table.
This contradicts the individual involution obstructions.
-/
namespace PhaseTwo.ManuscriptLate.Diagram
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.PhaseTwo.AC CharTwo.DegreeTable
open CharTwo.Extension.FaceData PhaseTwo.ManuscriptLate.SymplecticBlocks
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {s : Slope d} {p x y : Node d} {m n : ℕ}
open PhaseTwo.DerivedCover PhaseTwo.Rep PhaseTwo.ManuscriptLate.Blocks
open PhaseTwo.ManuscriptLate.Perpendicular

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem realize (hs : Semisimple G) (hc : SimplyConnected G)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ))
    {R : CartanSystem n} (c : Component d R) : ReducedType K R := by
  let S := Finset.univ.image c.node
  obtain ⟨B,_,_,_,L,J,e,ι,⟨h⟩⟩ := exists_factor hs hc d S
  have ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0 := by
    intro i hi j hj
    have hn := Finset.mem_compl.mp hj
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    have hne : c.node t ≠ j := fun he => hn (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,he⟩)
    have ht := (root_structure K G hs.reductive F d).1.support
    have hz : off d (c.node t) j = 0 := by
      refine le_antisymm (le_of_not_gt fun hp => ?_) (off_nonneg ht _ _)
      obtain ⟨u,hu⟩ := c.closed t j hp
      exact hn (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩)
    apply (cartan_zero _ _).mpr
    rw [off_entry,ite_eq_right hne,hz,sub_zero]
  choose f hf using fun i => (h.region (c.node i)).mp
    (Finset.mem_image_of_mem c.node (Finset.mem_univ _))
  have hb : Function.Bijective f := by
    constructor
    · intro i j he
      apply c.injective
      rw [← hf,← hf,he]
    intro i
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((h.region _).mpr ⟨i,rfl⟩)
    exact ⟨j,h.injective ((hf j).trans hj)⟩
  refine ⟨B,inferInstance,inferInstance,inferInstance,L,J,e,h.semisimple,h.simply,
    ⟨⟨Equiv.ofBijective f hb,?_⟩⟩,factor_reduced hs hc h ho hr⟩
  intro i j
  change cartan e (f i) (f j) = _
  rw [h.entry,hf,hf,c.entries]

theorem good (hs : Semisimple G) (hc : SimplyConnected G) (d : F.Data)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) : TypeAC d := by
  obtain ⟨rank,hd⟩ := root_structure K G hs.reductive F d
  apply (rowBound_iff_typeAC rank.support).mp
  by_contra h
  cases excluded rank.support hd h with
  | B hn c => exact no_B hn (realize hs hc hr c)
  | D hn c => exact no_D hn (realize hs hc hr c)
  | E6 c =>
    obtain ⟨_,_,_,_,_,_,_,hl,_,⟨ht⟩,hg⟩ := realize hs hc hr c
    exact (nonreduced_other hl.reductive (.E6 ht)).2 hg
  | E7 c =>
    obtain ⟨_,_,_,_,_,_,_,hl,_,⟨ht⟩,hg⟩ := realize hs hc hr c
    exact (nonreduced_other hl.reductive (.E7 ht)).2 hg
  | E8 c =>
    obtain ⟨_,_,_,_,_,_,_,hl,_,⟨ht⟩,hg⟩ := realize hs hc hr c
    exact (nonreduced_other hl.reductive (.E8 ht)).2 hg
  | F4 c =>
    obtain ⟨_,_,_,_,_,_,_,hl,_,⟨ht⟩,hg⟩ := realize hs hc hr c
    exact (nonreduced_other hl.reductive (.F4 ht)).2 hg
  | G2 c =>
    obtain ⟨_,_,_,_,_,_,_,hl,_,⟨ht⟩,hg⟩ := realize hs hc hr c
    exact (nonreduced_other hl.reductive (.G2 ht)).2 hg

end
end PhaseTwo.ManuscriptLate.Diagram
