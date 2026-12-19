import CharTwo.SymbolParityCongruence
import CharTwo.FlagChoices

/-! # The parity identities for every positive pair -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (d : F.Data) (red : G.Reductive)
include red

theorem parity : d.Parity := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  have hs := rank.spaces hr
  exact ⟨hs.support.signed,hs.lattice rank.central,
    (hs.longestRepresentative rank.central).involutive,hr⟩

/-- Congruence in the manuscript for every self-dual weight, with arbitrary central form. -/
theorem degree_mod_height (hx : x ∈ d.Γ) : d.degree x ≡ d.height x [ZMOD 2] :=
  (d.parity red).congruent hx

theorem height_root_even (ha : a ∈ d.roots) : Even (d.height a) := by
  rw [even_iff_two_dvd]
  simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    ((d.parity red).height_root ha)

end CharTwo.AffineGroup.Flag.Data
