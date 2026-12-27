import PhaseTwo.ManuscriptEarlySpecialHighest
import PhaseTwo.ManuscriptEarlySpecialCoefficient
import PhaseTwo.ManuscriptEarlySpecialEmbedding
import CharTwo.SymbolBiOrderDetection

/-! # Highest and lowering vectors in the inverse-twisted fourth cohomology -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable (K) (n : ℕ) [CharP K 2] [IsAlgClosed K] [NeZero n]

abbrev Cup := Untwist K (group K n).H
abbrev onCup := (group K n).cupUntwist (reductive K n).smooth
abbrev fourth := Untwist.sub ((group K n).Hq 4)
abbrev sq := squareEmbedding (reductive K n)

theorem torus_weight {x : N K n} {a : Lattice n}
    (h : ∀ t, (onN K n).act ((flag K n).T.τ t) x = (character a t : K) • x) :
    sq K n x ∈ (data K n).weight (onCup K n).rep a := by
  rintro _ ⟨t,rfl⟩
  change (onCup K n).rep.onPoints ((flag K n).T.τ t) _ =
    (flag K n).T.χ a ((flag K n).T.τ t) • sq K n x
  rw [AlgebraAction.act_rep,Torus.χ_apply,square_act,h,map_smul]

namespace Corner
variable {n} (c : Corner n)

theorem highest :
    (data K n).weights.Highest (onCup K n).rep.onPoints c.weight (sq K n (c.minor K)) := by
  refine ⟨torus_weight K n (c.minor_torus K),fun u hu => ?_⟩
  rw [AlgebraAction.act_rep,square_act,c.minor_upper K hu]

omit [IsAlgClosed K] in
theorem lift_ne : sq K n (c.minor K) ≠ 0 := by
  exact (map_ne_zero_iff _ (square_injective (reductive K n))).mpr (c.minor_ne K)

theorem lift_level : c.weight ∈ (data K n).Λ ∧
    sq K n (c.minor K) ∈ (data K n).W (onCup K n).rep ((data K n).height c.weight) ∧
    sq K n (c.minor K) ∉ (data K n).W (onCup K n).rep ((data K n).height c.weight - 1) := by
  obtain ⟨r,s⟩ := root_structure K (group K n) (reductive K n) (flag K n) (data K n)
  obtain ⟨e⟩ := ((data K n).both (reductive K n)).2.cohomology_weights.height
  exact e.highest_level (r.sectionData s (reductive K n)) (c.highest K) (c.lift_ne K)

theorem lowering_cup (t : K) :
    (onCup K n).act (trans K c.ab.ne' t) (sq K n (c.fromLeft K)) =
      sq K n (c.fromLeft K) + t • sq K n (c.minor K) + t^2 • sq K n (c.fromRight K) := by
  rw [square_act,c.lowering K,map_add,map_add,map_smul,map_smul]

theorem lowering_lie :
    (onCup K n).deriv (parameter K c.ab.ne').vector (sq K n (c.fromLeft K)) =
      sq K n (c.minor K) :=
  linear_coefficient (parameter K c.ab.ne') (onCup K n) (c.lowering_cup K)

end Corner

end
end PhaseTwo.Manuscript.Special
