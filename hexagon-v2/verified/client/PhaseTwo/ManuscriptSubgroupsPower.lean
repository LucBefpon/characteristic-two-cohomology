import PhaseTwo.ManuscriptSubgroupsHalf

/-! # Corollary 10.3, the upper subgroup has bounded unipotence exponent -/
namespace PhaseTwo.ManuscriptSubgroups
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice PhaseTwo.Manuscript.Forms PhaseTwo.ManuscriptSpringer
open PhaseTwo.ManuscriptPicard.Unipotent
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Field L] [Algebra K L] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {r p : ℕ} {T : G.Torus r} {η : F.Y}

variable [Algebra.FiniteType K A]

theorem upper_power [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (d : F.Data) (u : (Hull.scheme (F.T.rising d.twiceRho)).Point L) : Power p u := by
  let U := F.T.rising d.twiceRho
  let N := Hull.scheme U
  obtain ⟨n,h⟩ := uniform p G
  have hb (x : N.Point K) : x^(p^n : ℕ) = 1 := by
    have hx : (Hull.incl U).point x ∈ U := by
      exact (Hull.rational U (F.T.rising_closed d.twiceRho)).le ⟨x,rfl⟩
    apply Hull.point_inj U
    rw [map_pow,map_one]
    exact h K _ (CrossSection.Flags.rising_power p hx)
  have he : N.generic^(p^n : ℕ) = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply Hull.separating U
    intro x
    rw [← Point.extend_eval,← Point.extend_eval,map_pow,extend_generic,hb,map_one]
  refine ⟨n,?_⟩
  simpa only [map_pow,extend_generic,map_one] using congrArg (Point.extend u.eval) he

end
end PhaseTwo.ManuscriptSubgroups
