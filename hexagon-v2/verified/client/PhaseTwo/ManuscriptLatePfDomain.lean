import PhaseTwo.ManuscriptLatePfDouble

/-! # Proposition 12.1, the Pfaffian ideals are prime in every rank -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}
variable {alt : Bool}
variable (K) [CharP K 2]

abbrev proj (n r : ℕ) (alt : Bool) := Ideal.Quotient.mkₐ K (rankIdeal K n r alt)

theorem kernel_eq [Algebra K R] [CharP R 2] (h : Cuts r alt P v)
    (hi : LinearIndependent K (productAt (r := r) (alt := alt) P v)) :
    RingHom.ker (evaluation K P v).toRingHom = rankIdeal K n r alt := by
  let p := proj K n r alt
  have hle := (eval_test (K := K) h.alt v).mpr h
  let u := Ideal.Quotient.liftₐ _ (evaluation K P v) (fun _ ha => hle ha)
  have hu (x : Polys K n) : u (p x) = evaluation K P v x := rfl
  apply le_antisymm _ hle
  intro x hx
  change evaluation K P v x = 0 at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change p x = 0
  rcases subsingleton_or_nontrivial (RankRing K n r alt) with hs|hs
  · exact Subsingleton.elim _ _
  let := charP_of_injective_algebraMap (algebraMap K (RankRing K n r alt)).injective 2
  have he (t : Tableau n r alt) :
      u (productAt ((spGenP K n).map p) (fun i => p (spGenV K n i)) t) = productAt P v t := by
    have hp := val_map (generic K n) (spGenV K n) p.toRingHom t.val
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] at hp
    rw [productAt,← hp,hu]
    have hv := val_map (generic K n) (spGenV K n) (evaluation K P v).toRingHom t.val
    simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,eval_p h.alt,eval_v] at hv
    exact hv
  have hs := polynomial_span p (r := r) (alt := alt)
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha) x
  obtain ⟨g,hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  rw [← hu,← hg] at hx
  rw [← hg]
  have hrel : Finsupp.linearCombination K (productAt (r := r) (alt := alt) P v) g = 0 := by
    rw [Finsupp.linearCombination_apply]
    simpa only [Finsupp.sum,map_sum,map_smul,he] using hx
  have hg0 := (linearIndependent_iff.mp hi) g hrel
  rw [hg0,Finsupp.sum_zero_index]

def frame (n r : ℕ) (alt : Bool) : Polys K n →ₐ[K] Family n K :=
  evaluation K (pointP (witness K n r)) (pointV (witness K n r) alt)

theorem frame_kernel (n r : ℕ) (alt : Bool) :
    RingHom.ker (frame K n r alt).toRingHom = rankIdeal K n r alt := by
  obtain ⟨hs,hz,hr⟩ := witness_equations K n r
  exact kernel_eq K (point_cuts hs hz hr alt) (independent K n r alt)

theorem prime (n r : ℕ) (alt : Bool) : (rankIdeal K n r alt).IsPrime := by
  rw [← frame_kernel]
  exact RingHom.ker_isPrime _

theorem presentation_prime (n : ℕ) : (presentation K n).IsPrime := by
  rw [← full_rank]
  exact prime K n n false

end
end PhaseTwo.ManuscriptLate.Pf
