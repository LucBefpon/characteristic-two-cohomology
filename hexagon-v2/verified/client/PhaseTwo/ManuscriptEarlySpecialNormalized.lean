import PhaseTwo.ManuscriptEarlySpecialRankCoefficient

/-! # The normalized coefficients and inversion -/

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

open CharTwo.Highest CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data

omit [IsAlgClosed K] [NeZero n] in
theorem reverse_regular (f : Coord K n) (g : (group K n).Point K) :
    g.eval ((group K n).regularR (reversePt K n) f) = (g * reversePt K n).eval f := by
  rw [← regular_apply,regular_right,regular_apply]

theorem reverse_sep (f g : Coord K n)
    (h : ∀ u ∈ (flag K n).U, ∀ t : TorusPoints K n, ∀ v ∈ (flag K n).Uminus,
      (u * (torus K n).τ t * v * reversePt K n).eval f =
      (u * (torus K n).τ t * v * reversePt K n).eval g) : f = g := by
  let G := group K n
  let := (reductive K n).domain
  obtain ⟨rank, hr⟩ := root_structure K (group K n) (reductive K n) (flag K n) (data K n)
  have he : G.regularR (reversePt K n) f = G.regularR (reversePt K n) g := by
    apply sub_eq_zero.mp
    apply (rank.spaces hr).dense_product rank.central
    rintro u hu _ ⟨t,rfl⟩ v hv
    change (u * (torus K n).τ t * v).eval (_ - _) = _
    rw [map_sub,reverse_regular,reverse_regular,h u hu t v hv,sub_self]
  apply G.separating_of_smooth (reductive K n).smooth
  intro p
  have hy := congrArg (fun a => (p * (reversePt K n)⁻¹).eval a) he
  rwa [reverse_regular,reverse_regular,inv_mul_cancel_right] at hy

/-- Right label ωᵣ, left label ωₘ₋ᵣ. The longest lift here is the reverse permutation. -/
theorem coefficient_eq {r : ℕ} (hr : r ≤ n+1) :
    coefficient K n r = (group K n).regularR (reversePt K n)
      (principalMinor (reductive K n) (flag K n) (data K n) (first n (n+1-r))
        (first_dominant K _)) := by
  apply reverse_sep
  intro u hu t v hv
  have hn : reversePt K n * reversePt K n = 1 := by
    conv_rhs => rw [← inv_mul_cancel (reversePt K n),reverse_inv]
  rw [back_apply,back_cell K hu hv t hr,reverse_regular,mul_assoc _ (reversePt K n) (reversePt K n),
    hn,mul_one]
  exact ((principalMinor_spec (reductive K n) (flag K n) (data K n) _ (first_dominant K _)).at_product
    hu t hv).symm

theorem coefficient_inv {r : ℕ} (hr : r ≤ n+1) :
    (group K n).σ (coefficient K n r) = coefficient K n (n+1-r) := by
  apply reverse_sep
  intro u hu t v hv
  rw [← Point.inv_eval,mul_inv_rev,reverse_inv,front_apply,back_apply,
    back_cell K hu hv t (Nat.sub_le _ _),show n+1-(n+1-r) = r by omega,
    mul_inv_rev,mul_inv_rev,← mul_assoc,← map_inv,
    front_cell K (unipotents_inv hv) (unipotents_inv hu) t⁻¹,character_inv,character_neg]

end
end PhaseTwo.Manuscript.Special
