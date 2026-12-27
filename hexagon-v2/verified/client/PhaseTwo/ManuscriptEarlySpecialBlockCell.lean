import PhaseTwo.ManuscriptEarlySpecialRankBlock
import PhaseTwo.ManuscriptEarlySpecialTriangular

/-! # Diagonal characters in the principal-block determinants -/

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

variable {r : ℕ}

theorem front_cell {u v : (group K n).Point K} (hu : u ∈ (flag K n).Uminus)
    (hv : v ∈ (flag K n).U) (t : TorusPoints K n) (r : ℕ) :
    (((points K n K (u * (torus K n).τ t * v)).val).submatrix (front n r) (front n r)).det =
      (character (first n r) t).val := by
  rw [map_mul,map_mul,torus_matrix]
  have hd := block_det (q := front n r) Subtype.val_injective (points K n K u).val
    (points K n K v).val (fun i => (value t i).val)
    (fun i k hk => (lower K hu (front_out i hk).le).trans (Matrix.one_apply_ne (front_out i hk).ne))
    (fun i k hk => (upper K hv (front_out i hk).le).trans (Matrix.one_apply_ne (front_out i hk).ne'))
    (fun i j h => lower K hu h) (fun i j h => upper K hv h)
  apply hd.trans
  rw [first,char_sum,← Finset.prod_attach (initial n r),Units.coe_prod]
  simp only [character_letter]
  rfl

theorem back_cell {u v : (group K n).Point K} (hu : u ∈ (flag K n).U)
    (hv : v ∈ (flag K n).Uminus) (t : TorusPoints K n) (hr : r ≤ n+1) :
    (((points K n K (u * (torus K n).τ t * v)).val).submatrix (back n r) (back n r)).det =
      (character (-first n (n+1-r)) t).val := by
  rw [map_mul,map_mul,torus_matrix]
  have hd := block_det (q := back n r) back_injective (points K n K u).val
    (points K n K v).val (fun i => (value t i).val)
    (fun i k hk => (upper K hu (back_out i hk).le).trans (Matrix.one_apply_ne (back_out i hk).ne'))
    (fun i k hk => (lower K hv (back_out i hk).le).trans (Matrix.one_apply_ne (back_out i hk).ne))
    (fun i j h => upper K hu (Fin.rev_le_rev.mpr h)) (fun i j h => lower K hv (Fin.rev_le_rev.mpr h))
  apply hd.trans
  rw [← longest_first K hr,first,map_sum,char_sum,← Finset.prod_attach (initial n r),Units.coe_prod]
  simp only [longest_letter,character_letter]
  rfl

end
end PhaseTwo.Manuscript.Special
