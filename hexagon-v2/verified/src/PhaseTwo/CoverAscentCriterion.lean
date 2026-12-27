import PhaseTwo.CoverAscent

/-!
# A Laurent point criterion for semisimple simply connected groups

The condition on one generic point simultaneously guarantees that
the center belongs to the commutator subgroup on geometric points and
that every central isogeny splits over the maximal torus.
-/
namespace PhaseTwo.CoverAscent
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover
open scoped TensorProduct commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 690000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {π : Y.Hom G}
open SplitMap
variable [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K]

theorem generic_criterion (red : G.Reductive) :
    Semisimple G ∧ SimplyConnected G ↔
      ∃ (r : ℕ) (T : G.Torus r), T.Maximal ∧
        T.splitMap.hom (Laurent K r) (universal K r) ∈
          _root_.commutator (G.Point (Laurent K r)) := by
  constructor
  · rintro ⟨hs,hc⟩
    obtain ⟨r,T,hT,hw⟩ := torus_word hs hc
    exact ⟨r,T,hT,hw _ _⟩
  rintro ⟨r,T,hT,hw⟩
  refine ⟨semisimple_of_perfect red ?_,simply_of_torus red hT hw⟩
  apply top_unique
  rw [← Derived.center_generate red]
  refine sup_le le_rfl ?_
  intro x hx
  obtain ⟨t,rfl⟩ := Rep.fixed_maximal red hT (u := x) fun t =>
    (Subgroup.mem_center_iff.mp hx (T.τ t)).symm
  rw [← T.splitMap_ground]
  exact specialize_word T.splitMap hw t

end
end PhaseTwo.CoverAscent
