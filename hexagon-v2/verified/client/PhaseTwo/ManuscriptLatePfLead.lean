import PhaseTwo.ManuscriptLatePfRecover

/-! # Proposition 12.1, detecting the first term of an invariant -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable [CharP K 2]

theorem init_coeff {p : Polynomial R} {m : ℕ} {a : R} (hp : Initial p m a) :
    p.coeff m = a := by
  obtain ⟨q,rfl⟩ := hp
  have h := Polynomial.coeff_X_pow_mul (Polynomial.C a + Polynomial.X*q) m 0
  simpa using h

open MvPolynomial

theorem first_coeff (K : Type) [Field K] [CharP K 2]
    (g : Minors.Tableau n r → K) (s : Finset (Minors.Tableau n r))
    {x : Minors.Tableau n r} (hx : x ∈ s)
    (hmin : ∀ t ∈ s, height x.val ≤ height t.val) :
    ((frameMap K n r (∑ t ∈ s, g t • Minors.productAt (ordinary K n r) t)).coeff
      (height x.val)).coeff (signature x.val) = g x := by
  classical
  let u : Minors.Tableau n r → Coordinates n K := fun y =>
    if height y.val = height x.val then g y • monomial (signature y.val) 1 else 0
  have hh (y) (hy : y ∈ s) :
      Initial (g y • Minors.productAt (witness K n r) y) (height x.val) (u y) := by
    have ht := (tableau_initial K y).smul (g y)
    by_cases he : height y.val = height x.val
    · rw [show u y = _ from ite_eq_left he,← he]
      exact ht
    rw [show u y = 0 from ite_eq_right he]
    exact ht.lower (lt_of_le_of_ne (hmin y hy) (Ne.symm he))
  have hs := init_coeff (Initial.sum hh)
  simp only [ordinary,map_sum,map_smul,frame_product]
  rw [hs,coeff_sum,sum_eq_single_of_mem x hx]
  · have hu : u x = g x • monomial (signature x.val) 1 := ite_eq_left rfl
    rw [hu,coeff_smul,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one]
  intro y _ hy
  have hne : signature y.val ≠ signature x.val := fun h => hy (signature_injective h)
  unfold u
  split
  · simp [coeff_monomial,hne]
  simp

end
end PhaseTwo.ManuscriptLate.Pf
