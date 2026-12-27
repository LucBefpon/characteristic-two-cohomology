import PhaseTwo.ManuscriptEarlySpecialOrbitIso
import PhaseTwo.ManuscriptEarlySpecialLattice
import PhaseTwo.ManuscriptIdealOnto
import PhaseTwo.ManuscriptOrbitCover

/-! # The open representative of a rank stratum and normality of both closures -/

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

abbrev movePoint {K : Type} [Field K] [CharP K 2]
    (x : Null (group K n)) (g : (group K n).Point K) := CharTwo.AstraSprint.Lines.tr x g

structure Label (x : Null (group K n)) where
  g : (group K n).Point K
  w : (flag K n).P ≃ₗ[ℤ] (flag K n).P
  σ : Equiv.Perm (I n)
  ho : OpenAt (flag K n) (expPoint (reductive K n) (movePoint x g)).val
  hw : (flag K n).Implements (expPoint (reductive K n) (movePoint x g)).val w.toLinearMap
  hs : Ordered σ
  hp : ∀ i, w (letter i) = letter (σ i)
  hz : ∀ i j, i ≠ σ j →
    points K n K (expPoint (reductive K n) (movePoint x g)).val i j = 0

theorem label (x : Null (group K n)) : Nonempty (Label K x) := by
  obtain ⟨g,ho,w,hw,_,_,hs⟩ := exists_open_pair (reductive K n) (data K n) x
  obtain ⟨σ,hp,hz⟩ := normalizer_permutation K hw
  exact ⟨g,w,σ,ho,hw,ordered_of_signs K hp hs,hp,hz⟩

namespace Label
variable {K} {x : Null (group K n)} (a : Label K x)

theorem cell : OpenCell (flag K n) (expPoint (reductive K n) x).val
    (expPoint (reductive K n) (movePoint x a.g)).val := by
  refine ⟨1,Subgroup.one_mem _,1,Subgroup.one_mem _,?_⟩
  rw [one_mul,mul_one]
  exact ⟨isConj_iff.mpr ⟨a.g,(expPoint_equivariant (reductive K n) a.g x).symm⟩,a.ho⟩

theorem defect (h : 2 * pairs a.σ < n+1) : f_w a.w = 0 := by
  have hi : Function.Involutive a.w := by
    intro y
    induction y using letter_induction with
    | h0 => simp
    | hl i => rw [a.hp,a.hp,a.hs.involutive]
    | ha x y hx hy => rw [map_add,map_add,hx,hy]
    | hc k x h => rw [map_smul,map_smul,h]
  obtain ⟨c,hc⟩ := a.hs.exists_fixed h
  apply (defect_eq_zero_iff _ hi).mpr
  refine le_antisymm (range_sub_le_antiFixed _ hi) ?_
  intro y hy
  obtain ⟨z,hz⟩ := difference_of_fixed a.hp a.hs hc ((mem_antiFixed _ _).mp hy)
  exact ⟨z,hz.symm⟩

end Label

theorem both_normal (x : Null (group K n)) :
    IsIntegrallyClosed (GroupCoord (reductive K n) x) ∧
      IsIntegrallyClosed (AstraSprint.Orbit.Coord x.property) := by
  obtain ⟨a⟩ := label K x
  have hn := (sufficient (d := data K n) (reductive K n) x a.hw a.cell
    (included a.hp K a.hs)).2
  let := group_domain (reductive K n) x
  let := (orbitIso K x).symm.toRingEquiv.isDomain
  exact ⟨hn,IsIntegrallyClosed.of_equiv (orbitIso K x).toRingEquiv⟩

end
end PhaseTwo.Manuscript.Special
