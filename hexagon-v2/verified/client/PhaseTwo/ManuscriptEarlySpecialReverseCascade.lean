import PhaseTwo.ManuscriptEarlySpecialMinorN

/-! # The reverse permutation as a product of standard cascade representatives -/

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
open CharTwo.Extension.Rigidity CharTwo.Highest

private theorem rescale_conj (t : TorusPoints K n) {a : Lattice n} (r : (data K n).Root a) :
    (Root.rescale r (character (-a) t)).n =
      MulAut.conj ((flag K n).T.τ t) r.n := by
  let s := Root.rescale r (character (-a) t)
  change s.n = _
  rw [s.representative,r.representative,map_mul,map_mul]
  have hp : s.plus.u 1 = MulAut.conj ((flag K n).T.τ t) (r.plus.u 1) := by
    change r.plus.u (↑((character (-a) t)⁻¹) * 1) =
      (flag K n).T.τ t * r.plus.u 1 * ((flag K n).T.τ t)⁻¹
    rw [r.plus.scales,character_neg,inv_inv]
  have hm : s.minus.u 1 = MulAut.conj ((flag K n).T.τ t) (r.minus.u 1) :=
    (r.minus.scales _ _).symm
  rw [hp,hm]

theorem reverse_cascade :
    ∃ r : (data K n).CascadeParameters, r.n = reversePt K n := by
  let F := flag K n
  let d := data K n
  let red := reductive K n
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  have er : r.n⁻¹ = r.n := inv_eq_of_mul_eq_one_right (by rw [← pow_two,(r.manuscript red).1])
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := conjugate_lifts_by_torus red d (reverse_longest K)
    (cascade_implements red r) (reverse_inv K) er
  let q : d.CascadeParameters := ⟨fun i => Root.rescale (r.root i) (character (-i.val) t)⟩
  refine ⟨q,?_⟩
  rw [← ht]
  change q.n = (MulAut.conj (F.T.τ t)) r.n
  rw [CascadeParameters.n,CascadeParameters.n,map_list_prod,List.map_map]
  apply congrArg List.prod
  exact List.map_congr_left fun i _ => rescale_conj K t (r.root i)

/-- Lean indexes this coefficient by its left weight. The right weight
in the manuscript is the opposition partner. -/
theorem normalized_minors :
    ∃ q : (data K n).CascadeParameters, q.n = reversePt K n ∧
    ∀ r : ℕ, r ≤ n+1 →
      extremalCoeff (reductive K n) (flag K n) (data K n) q
        (first n (n+1-r)) (first_dominant K _) = coefficient K n r := by
  obtain ⟨q,hq⟩ := reverse_cascade (n := n) K
  refine ⟨q,hq,fun r hr => ?_⟩
  rw [extremalCoeff,hq,coefficient_eq K hr]

end
end PhaseTwo.Manuscript.Special
