import PhaseTwo.ABComplementCentralizer
import PhaseTwo.ABComplementCell

/-! # Three geometric characterizations of Levi subgroups -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {B : Type} [CommRing B] [Algebra K B] {L : AffineGroup K B} {ι : L.Hom G}


/-- Pointwise centralization of the entire torus already puts a point
in its connected centralizer when this is presented by a reductive Levi. -/
theorem full_centralizer (redL : L.Reductive) (red : G.Reductive) (hc : ι.ClosedImmersion)
    (he : (ι.point (R := K)).range = T.central ⊤) :
    (ι.point (R := K)).range = Subgroup.centralizer (T.τ.range : Set (G.Point K)) := by
  let := G.finite_lie
  obtain ⟨μ,hμ,_⟩ := T.regular_line_exists T.local_split
  apply le_antisymm (he.le.trans (T.central_commutes _))
  intro g hg
  apply (fixed_regular redL red hc he hμ g).mpr
  exact fun z => Subgroup.mem_centralizer_iff.mp hg _ ⟨cocharacter μ z,rfl⟩

theorem levi_iff_centralizer (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ι.ClosedImmersion ∧ ∃ (s : ℕ) (D : G.Torus s),
      (ι.point (R := K)).range = Subgroup.centralizer (D.τ.range : Set (G.Point K)) := by
  constructor
  · rintro ⟨hc,s,D,he⟩
    exact ⟨hc,s,D,full_centralizer redL red hc he⟩
  rintro ⟨hc,s,D,he⟩
  exact isLevi_of_centralizer redL hc D he

/-- This characterization tests the product and intersection on geometric
points. No smoothness or scheme splitting of the product is required. -/
theorem levi_iff_complement (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ι.ClosedImmersion ∧ ∃ (s : ℕ) (T : G.Torus s) (η : Lattice s),
      Complement T η (ι.point (R := K)).range := by
  constructor
  · rintro ⟨hc,s,D,he⟩
    let := G.finite_lie
    obtain ⟨μ,hμ,_⟩ := D.regular_line_exists D.local_split
    exact ⟨hc,s,D,μ,complement_of_fixed (fixed_regular redL red hc he hμ)⟩
  rintro ⟨hc,s,D,μ,h⟩
  exact h.levi redL hc

theorem levi_iff_fixed (redL : L.Reductive) (red : G.Reductive) :
    IsLevi ι ↔ ι.ClosedImmersion ∧ ∃ (s : ℕ) (T : G.Torus s) (η : Lattice s),
      T.RegularLine η ∧ ∀ g, g ∈ (ι.point (R := K)).range ↔ Fixed T η g := by
  constructor
  · rintro ⟨hc,s,D,he⟩
    let := G.finite_lie
    obtain ⟨μ,hμ,_⟩ := D.regular_line_exists D.local_split
    exact ⟨hc,s,D,μ,hμ,fixed_regular redL red hc he hμ⟩
  rintro ⟨hc,s,D,μ,_,h⟩
  exact (complement_of_fixed h).levi redL hc

end
end PhaseTwo.ABComplement
