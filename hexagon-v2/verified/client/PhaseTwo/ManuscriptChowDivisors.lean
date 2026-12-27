import PhaseTwo.ManuscriptChowMultiplicity

/-!
# Integral cycles in codimension three
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra Cardinal
open scoped nonZeroDivisors
variable [Algebra F R] [Algebra F A] [Algebra F B]

variable (F) (R)

abbrev Component := {P : Ideal R // P.IsPrime ∧ trdeg F (R ⧸ P) + 3 = trdeg F R}
instance componentPrime (P : Component F R) : P.val.IsPrime := P.property.1
abbrev IntegralCycles := Component F R →₀ ℤ

variable {R} {I J : Ideal R}

theorem dim_le (h : I ≤ J) : trdeg F (R ⧸ J) ≤ trdeg F (R ⧸ I) := by
  apply trdeg_le_of_surjective (Ideal.Quotient.factorₐ F h)
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I x,rfl⟩

theorem dim_lt [Algebra.FiniteType F R] [I.IsPrime] [J.IsPrime] (h : I < J) :
    trdeg F (R ⧸ J) < trdeg F (R ⧸ I) := by
  let q := Ideal.Quotient.factorₐ F h.le
  refine dimension_drop q (fun y => ?_) fun hi => h.not_ge fun x hx => ?_
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I x,rfl⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hi
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem bounded (h : (codimThree F R).bound I) (g : I ≤ J) : (codimThree F R).bound J := by
  rcases h with h|h
  · exact Or.inl (top_le_iff.mp (h ▸ g))
  exact Or.inr ((add_le_add_left (dim_le F g) _).trans h)

variable {F}
theorem smaller_off (P : Component F R) (h : (codimThree F R).lower I) : ¬ I ≤ P.val := by
  intro hle
  rcases h with rfl|h
  · exact P.property.1.ne_top (top_le_iff.mp hle)
  exact h.not_ge (P.property.2 ▸ add_le_add_left (dim_le F hle) 3)

theorem components_disjoint [Algebra.FiniteType F R] {P Q : Component F R}
    (h : P ≠ Q) : ¬ P.val ≤ Q.val := by
  intro hle
  have ht := dim_lt F (lt_of_le_of_ne hle fun he => h (Subtype.ext he))
  have h' := (Cardinal.add_lt_add_iff_of_right_lt_aleph0 (show (3 : Cardinal.{0}) < ℵ₀ by simp)).mpr ht
  rw [P.property.2,Q.property.2] at h'
  exact lt_irrefl _ h'

end
end PhaseTwo.ManuscriptChow
