import PhaseTwo.ManuscriptEarlySpecialCupLines

/-! # Generation by the squares and the middle Weyl orbit -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration CharTwo.PhaseTwo.AC
variable (K) [CharP K 2] [IsAlgClosed K] [NeZero n]

open PhaseTwo.Orbit
open CharTwo.AffineGroup.AlgebraAction

open PhaseTwo.Rep PhaseTwo.ManuscriptOrbit PhaseTwo.ManuscriptIdeal
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Spin
open PhaseTwo.Manuscript.Hull
variable {s : ℕ} (h : 2*s = n+1)

variable {P : Subalgebra K (Cup K n)} (hp : ∀ z : N K n, sq K n z ∈ P)
    (hm : ∀ σ, (onCup K n).act (permPt K σ) (middleLift K h) ∈ P)

include hm in
theorem middle_produces :
    Produces (data K n) (onCup K n) P (first n s) (middleLift K h) := by
  obtain ⟨q⟩ := ((data K n).both (reductive K n)).2.cohomology_weights.good
  obtain ⟨Q⟩ := PhaseTwo.ABDegree.algebra_sub q
  apply produce_minuscule (reductive K n) (good_full (reductive K n) Q)
    (first_minuscule K s) (middle_highest K h)
  intro w hw
  obtain ⟨σ,hσ⟩ := reflects_by_permutation K w hw
  refine ⟨_,hσ,?_⟩
  rw [act_rep,permPt,← map_inv,permMat_inv]
  exact hm σ⁻¹

include hp in
theorem ordinary_produces {a : Lattice n} (ha : (data K n).Dominant a)
    (hl : ∃ b, a = b - (data K n).w₀ b) :
    ∃ x ∈ Hi K a, x ≠ 0 ∧ Produces (data K n) (onCup K n) P a x := by
  obtain ⟨H,⟨Q⟩⟩ := ManuscriptIdeal.top (reductive K n) (data K n)
  obtain ⟨u,hu,hh⟩ := (H.support a).mpr ⟨ha,hl⟩
  have he := fromI_equivariant K (n := n)
  have hl' := (PhaseTwo.Manuscript.Hull.highest_iff (reductive K n)).mpr hh
  have hi : Function.Injective (fromI K n) :=
    (square_injective (reductive K n)).comp (translateIso K n).injective
  refine ⟨fromI K n u,(highestMap he (data K n) a ⟨u,hl'⟩).property,
    (map_ne_zero_iff _ hi).mpr hu,?_⟩
  exact produces_image (reductive K n) he (fun b => hp (translateIso K n b)) Q hl'

include hp hm in
theorem generated : P = ⊤ := by
  apply produces_top (d := data K n) (X := onCup K n) (reductive K n)
  intro a x hx
  by_cases he : x = 0
  · subst x; exact Produces.zero
  obtain ⟨b,hb,ha⟩ := lattice_cases K h (cup_support K hx he)
  obtain ⟨v,hv,hn,hp'⟩ := ordinary_produces K hp hb ⟨b,rfl⟩
  rcases ha with rfl|rfl
  · obtain ⟨c,rfl⟩ := cup_line K hv hn hx
    exact hp'.smul c
  have hm' := middle_highest K h
  have ht := (highestProduct (X := onCup K n) (a := b - (data K n).w₀ b)
    (b := first n s) (d := data K n) ⟨v,hv⟩ ⟨middleLift K h,hm'⟩).property
  obtain ⟨c,rfl⟩ := cup_line K ht (cup_product K hn (middle_nonzero K h)) hx
  exact (Produces.mul (reductive K n) hb (first_dominant K s) hv hm' hp'
    (middle_produces K h hm)).smul c

end
end PhaseTwo.Manuscript.Special
