import PhaseTwo.ManuscriptPicardSplit

/-!
# A common multiplier for all factors

An operator commuting with the base ring acts on either side of a
split multiplication pairing by a single scalar in the extension.
The matrix entries generate the unit ideal, so the multiplier is regular.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {R A M L : Type} [CommRing R] [CommRing A] [CommGroup M]
    [Field L] [Algebra R L] [IsFractionRing R L] {f : R →+* A}
    {I J U V : Submodule R L} {c d : M}

theorem common [IsDomain A] (h : I*J = 1) (f : R →+* A) (p : A → A)
    (hp : ∀ (a : A) (r : R), p (a*f r) = p a * f r) (u : I → A) (v : J → A)
    (he : ∀ i j, f (pair h i j) = u i * v j) :
    ∃ b, ∀ i, p (u i) = b * u i := by
  obtain ⟨x,y,hxy⟩ := pair_nonzero h f
  have hz (i : I) (j : J) :
      p (u x) * f (pair h i j) = p (u i) * f (pair h x j) := by
    rw [← hp,← hp,he,he,mul_left_comm]
  let P : Ideal A :=
    { carrier := {a | u x ∣ p (u x) * a}
      zero_mem' := by change u x ∣ _; rw [mul_zero]; exact dvd_zero _
      add_mem' := by
        intro a b ha hb
        change u x ∣ _
        rw [mul_add]
        exact dvd_add ha hb
      smul_mem' := by
        intro b a ha
        change u x ∣ _
        rw [smul_eq_mul,mul_left_comm]
        exact dvd_mul_of_dvd_right ha _ }
  have hh : u x ∣ p (u x)*1 := by
    apply generate h f P
    intro i j
    change u x ∣ _
    rw [hz,he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_one] at hh
  obtain ⟨b,hb⟩ := hh
  refine ⟨b,fun i => ?_⟩
  apply mul_right_cancel₀ hxy
  rw [← hz,hb,he,he]
  ring

end PhaseTwo.ManuscriptPicard
