import PhaseTwo.ManuscriptSteinbergSelfMeet
import PhaseTwo.ManuscriptSteinbergSelfDecompose

/-! # Adjustment by the normalizer in arbitrary positive characteristic -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.AffineGroup CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

namespace Centralizer

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [IsAlgClosed K] [Algebra.FiniteType K A] {r : ℕ}

/-- Adjust a transporter inside any closed subgroup containing the
two tori. In odd characteristic work in its identity component and use
the commuting-position argument there. -/
theorem adjust (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (T : G.Torus r) (h : T.Maximal) : T.Adjust := by
  by_cases hp : p = 2
  · subst p
    exact T.adjust hs.smooth h
  let := hs.domain p
  obtain ⟨M,hM,hm⟩ := power p T h G.separating_of_reduced
  intro H hh ht g hg
  let S := T.moved g
  have ht' : T.τ.range ≤ neutral H := subset_neutral ht T.connected_points T.τ.range.one_mem
  have hs' : S.τ.range ≤ neutral H :=
    subset_neutral (T.moved_le g hg) S.connected_points S.τ.range.one_mem
  obtain ⟨k,hk,hc⟩ := meet_in p hp (neutral_closed hh) (neutral_connected H) S T hs' ht'
  refine ⟨k,neutral_le _ hk,Subgroup.mem_normalizer_iff''.mpr fun x => ?_⟩
  let U := T.moved (g*k)
  have hu : U.τ.range ≤ T.τ.range := by
    intro y hy
    obtain ⟨_,⟨s,rfl⟩,rfl⟩ := U.pow_surjective hM hy
    apply hm
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨t,rfl⟩
    have e : U.τ s = k⁻¹*S.τ s*k := by
      simp only [U,S,Torus.moved_apply,mul_inv_rev,mul_assoc]
    rw [e]
    exact (hc s t).symm
  have he : T.τ.range = U.τ.range := Torus.moved_maximal h (g*k) T hu
  exact (T.moved_mem (g*k) x).trans (by rw [← show T.τ.range = (T.moved (g*k)).τ.range from he])

theorem borel (p : ℕ) [Fact p.Prime] [CharP K p] (hs : SmoothConnected G)
    (T : G.Torus r) (h : T.Maximal) : T.BorelConjugacy := by
  let := hs.domain p
  exact (adjust p hs T h).borel

end Centralizer

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
