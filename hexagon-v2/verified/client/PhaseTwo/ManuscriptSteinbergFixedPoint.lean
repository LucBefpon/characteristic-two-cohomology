import PhaseTwo.ManuscriptSteinbergExtreme

/-! # The positive contracted product fixes a line in the projective flag orbit -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

theorem highest [Infinite K] (h : LineOrbit π D) (T : G.Torus r) (η : Lattice r) :
    ∃ x ∈ D, x ≠ 0 ∧ T.half η ≤ Projective.line π x := by
  let := h.finite
  let s := T.split_regular h.regular
  obtain ⟨x,hx,hn,i,hi,hm⟩ := extreme s h.cone η
  refine ⟨x,hx,hn,fun g hg => ?_⟩
  obtain ⟨t,u,hu,rfl⟩ := T.torus_factor_exists hg
  have he : π u x = x := by
    apply sub_eq_zero.mp
    apply s.zero_of_proj
    intro j
    rcases le_or_gt (Lattice.pair j η) (Lattice.pair i η) with hj|hj
    · exact T.rising_strict s h.regular hu hi hj
    have hz := h.cone.stable u 1 x hx
    rw [one_smul] at hz
    rw [map_sub,show s.proj j (π u x) = 0 from by_contra fun h' => hj.not_ge (hm _ hz j h'),
      show s.proj j x = 0 from by_contra fun h' => hj.not_ge (hm _ hx j h'),sub_self]
  exact ⟨(character i t : K),by rw [map_mul,mul_apply_eq_comp,he,T.test_eig_iff.mp hi]⟩


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
