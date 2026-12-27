import PhaseTwo.ManuscriptEarlySpecialMiddleLattice
import PhaseTwo.RepCFaceUpper

/-! # The one-dimensional highest lines and the ordinary square subalgebra -/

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

abbrev Hi (a : Lattice n) := Highest (data K n) (onCup K n).rep a

theorem cup_support {a : Lattice n} {x : Cup K n} (hx : x ∈ Hi K a) (hn : x ≠ 0) :
    a ∈ (data K n).Λ := by
  obtain ⟨r,t⟩ := root_structure K (group K n) (reductive K n) (flag K n) (data K n)
  obtain ⟨e⟩ := ((data K n).both (reductive K n)).2.cohomology_weights.height
  exact (e.highest_level (r.sectionData t (reductive K n))
    ((PhaseTwo.Manuscript.Hull.highest_iff (reductive K n)).mp hx) hn).1

theorem cup_line {a : Lattice n} {x y : Cup K n} (hx : x ∈ Hi K a) (hn : x ≠ 0)
    (hy : y ∈ Hi K a) : ∃ c : K, y = c • x := by
  let i : (data K n).Λ := ⟨a,cup_support K hx hn⟩
  obtain ⟨e⟩ := ((data K n).both (reductive K n)).2.cohomology_weights.upper
  have hl (z : Cup K n) (hz : z ∈ Hi K a) : ∃ c : K, z = c • (highestVec e i).val := by
    have hv := (PhaseTwo.Manuscript.Hull.highest_iff (reductive K n)).mp hz
    let w : (onCup K n).upperFixed (flag K n) :=
      ⟨z,fun g hg => by rw [← act_rep];exact hv.2 g hg⟩
    have h := highest_projection e w i
    rw [((data K n).split _).proj_same (show w.val ∈ (data K n).weight _ i.val from hv.1)] at h
    exact ⟨_,h⟩
  obtain ⟨c,hc⟩ := hl x hx
  obtain ⟨d,hd⟩ := hl y hy
  let v : Cup K n := (highestVec e i).val
  change x = c • v at hc
  change y = d • v at hd
  have hc0 : c ≠ 0 := fun he => hn (by rw [hc,he];exact zero_smul K v)
  exact ⟨d*c⁻¹,by rw [hd,hc,← mul_smul,mul_assoc,inv_mul_cancel₀ hc0,mul_one]⟩

theorem cup_product {x y : Cup K n} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  let := G2SL4.reductive_cone_isDomain (group K n) (reductive K n) (flag K n) (data K n)
  have he {x : Cup K n} : readCup K n x ≠ 0 ↔ x ≠ 0 := map_ne_zero_iff _ (readCup_injective K)
  rw [← he,map_mul]
  exact mul_ne_zero (he.mpr hx) (he.mpr hy)

abbrev fromI (n : ℕ) [NeZero n] : loci K n →ₐ[K] Cup K n :=
  (sq K n).comp (translateIso K n).toAlgHom

theorem fromI_equivariant : PhaseTwo.Manuscript.Hull.Equivariant
    ((group K n).involutionAction (reductive K n).smooth).rep (onCup K n).rep
    (fromI K n).toLinearMap := by
  intro g a
  rw [act_rep,act_rep]
  change sq K n (translateIso K n _) = (onCup K n).act g (sq K n (translateIso K n a))
  rw [square_act,translate_equivariant]

end
end PhaseTwo.Manuscript.Special
