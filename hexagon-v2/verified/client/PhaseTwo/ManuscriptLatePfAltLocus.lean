import PhaseTwo.ManuscriptLatePfAltGram

/-! # Proposition 12.1, the reduced alternating rank locus

The quotient in alternating coordinates is reduced by the frame
injection. The universal alternating matrix satisfies the full minor
conditions, and all reduced points of that locus factor uniquely.
-/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Y : Rect n R} {I H : Col n}

abbrev AltRing (K : Type) [Field K] (n r : ℕ) := RankRing K n r true
def alternating (K : Type) [Field K] (n r : ℕ) : Mat n (AltRing K n r) :=
  (spGenP K n).map (proj K n r true)

variable (K) [CharP K 2]

theorem alt_domain (n r : ℕ) : IsDomain (AltRing K n r) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (prime K n r true)

theorem alt_char (n r : ℕ) : CharP (AltRing K n r) 2 :=
  let := alt_domain K n r
  charP_of_injective_algebraMap (algebraMap K (AltRing K n r)).injective 2

attribute [local instance] alt_domain alt_char

theorem alt_facts (n r : ℕ) :
    Cuts r true (alternating K n r) (fun i => proj K n r true (spGenV K n i)) :=
  (rank_test (proj K n r true).toRingHom).mp (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)

theorem alt_v (n r : ℕ) : (fun i => proj K n r true (spGenV K n i)) = 0 :=
  (alt_facts K n r).alternating rfl

def altFrame (n r : ℕ) : AltRing K n r →ₐ[K] Family n K :=
  Ideal.Quotient.liftₐ _ (frame K n r true) (fun _ ha => by
    rw [← frame_kernel] at ha
    exact ha)

theorem altFrame_inj (n r : ℕ) : Function.Injective (altFrame K n r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (rankIdeal K n r true) x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← frame_kernel]; exact hx)

theorem altFrame_image (n r : ℕ) :
    (alternating K n r).map (altFrame K n r) = pointP (witness K n r) :=
  eval_p (K := K) (point_alt (witness_equations K n r).1) (pointV _ true)

theorem altFrame_product (t : Tableau n r true) :
    altFrame K n r (productAt (alternating K n r) 0 t) =
      Minors.productAt (witness K n r) (double t) := by
  have he := val_map (alt_facts K n r).alt 0 (altFrame K n r).toRingHom t.val
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,altFrame_image,Pi.zero_apply,map_zero] at he
  exact he.trans (word_entry (witness_equations K n r).1 true t.val
    (fun I hi => (t.property.allowed I hi).2.2))

theorem alternating_cut (n r : ℕ) : Cut r (alternating K n r) := by
  intro I H hi
  apply altFrame_inj K n r
  rw [map_zero]
  have h := minor_map (alternating K n r) I H (altFrame K n r).toRingHom
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,altFrame_image] at h
  exact h.trans (witness_cut K n r I H hi)

variable {K} [CharP R 2]

theorem alternating_square (h : Alternating P) : pointP P = P.map (frobenius R 2) := by
  ext i j
  rw [pointP,Matrix.of_apply,h.diag,zero_mul,add_zero]
  rfl

theorem alt_cuts [IsReduced R] (h : Alternating P) (hm : P * sympJ R n * P = 0)
    (hr : Cut r P) : Cuts r true P 0 := by
  have hs : P.transpose = P := Matrix.ext fun _ _ => h.symm _ _
  have ht := point_cuts hs hm hr true
  rw [alternating_square h] at ht
  refine ⟨⟨h,Matrix.mulVec_zero _,hm,fun j hj _ => scalar_vanish h hm j hj⟩,?_,fun _ => rfl⟩
  intro I hi
  apply frobenius_inj R 2
  rw [extended_map h,map_zero]
  rw [show (fun i => frobenius R 2 ((0 : Letter n → R) i)) = 0 from funext (fun _ => map_zero _)]
  exact ht.rank I hi

end
end PhaseTwo.ManuscriptLate.Pf
