import PhaseTwo.ManuscriptLateDiagramDescent

/-! # Theorem 12.6, necessity in every type and central lattice

The original square equations first force a semisimple group with
étale simply connected cover. The component argument applies there.
After descending the row bound, the normality and quadratic arguments
exclude the remaining nonsymplectic factors and the central quotient.
-/
namespace PhaseTwo.ManuscriptLate
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC PhaseTwo.DerivedCover PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 980000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem type_of_group_reduced (red : G.Reductive) (d : F.Data)
    (hr : IsReduced (A ⧸ Inversion.equations G.σ)) : TypeAC d := by
  obtain ⟨hs,⟨B,_,_,_,L,π,h,he⟩⟩ := reduced_cover red (.inr hr)
  have rh := h.reductive
  have hl := (semisimple_isogeny_iff red rh h.isogeny).mpr hs
  obtain ⟨J⟩ := flag_existence K L rh
  obtain ⟨e⟩ := J.data_exists rh
  have hh := Diagram.good hl h.simply e
    ((EtalePower.group_reduced_iff rh h.isogeny he).mp hr)
  have hπ := h.isogeny
  obtain ⟨b⟩ := (hπ.pushFlag rh red J).data_exists red
  have hi := hπ.characterPull_injective rh red J
  obtain ⟨g,hg⟩ := Classical.cartan_transport (d := b) (e := e) (hπ.characterPull rh red J)
    (hπ.roots_image_eq rh red e b) (fun _ _ _ _ h => hi h)
    (fun _ _ _ _ _ _ h => hi (by rw [map_add,h]))
    (fun a _ hb => hπ.pair_push rh red e b hb (hπ.root_pull rh red e b hb) a)
  apply (DRefine.type_independent red d b).mpr
  apply (rowBound_iff_typeAC (root_structure K G red _ b).1.support).mp
  intro i
  have hv := hh.rowBound (root_structure K L rh J e).1.support (g i)
  rw [← Equiv.sum_comp g (off e (g i))] at hv
  simpa only [off,← hg,g.injective.eq_iff] using hv

/-- Either unreduced scheme being reduced forces a semisimple simply
connected group all of whose components are symplectic, including the
one-node and two-node coincidences. -/
theorem necessary (red : G.Reductive) (d : F.Data)
    (h : IsReduced (G.Q ⧸ G.polyD.equations) ∨ IsReduced (A ⧸ Inversion.equations G.σ)) :
    Semisimple G ∧ SimplyConnected G ∧ SymplecticBlocks.AllC d := by
  rcases h with h|h
  · exact Metric.necessary red d (.inl h)
  exact Classical.necessary_AC red (type_of_group_reduced red d h) (.inr h)

end
end PhaseTwo.ManuscriptLate
