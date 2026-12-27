import PhaseTwo.ManuscriptLinearMinimal

/-! # The displayed GLₙ equations on test algebras -/
namespace PhaseTwo.ManuscriptLate.LinearCone.Minimal
noncomputable section
open Finset Minors
open CharTwo.ExtensionA204.ConcreteExamples
open Pf (Wanted)
set_option autoImplicit false
set_option maxHeartbeats 980000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n r : ℕ}
variable [CharP K 2]

/-- The notation `det(t I + X)` in characteristic two. -/
def determinant (Y : Sq n R) : Polynomial R :=
  (Matrix.scalar (Fin n) Polynomial.X + Y.map Polynomial.C).det

theorem determinant_eq [CharP R 2] (Y : Sq n R) : determinant Y = Y.charpoly := by
  rw [determinant,Matrix.charpoly,Matrix.charmatrix,sub_eq_add_neg]
  congr 2
  ext i j
  rw [Matrix.neg_apply,CharTwo.neg_eq]
  rfl

theorem determinant_coeff [CharP R 2] (Y : Sq n R) :
    determinant Y = Polynomial.X ^ n ↔
      ∀ j, 1 ≤ j → j ≤ n → Y.charpoly.coeff (n-j) = 0 := by
  rw [determinant_eq]
  constructor
  · intro h j hj ht
    rw [h,Polynomial.coeff_X_pow]
    split <;> first | rfl | omega
  intro h
  ext d
  rw [Polynomial.coeff_X_pow]
  obtain h0 | h0 := subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have hd : Y.charpoly.natDegree = n := by simp
  rcases lt_trichotomy d n with hl|rfl|hg
  · rw [ite_eq_right hl.ne]
    simpa only [Nat.sub_sub_self hl.le] using h (n-d) (by omega) (by omega)
  · rw [ite_eq_left rfl]
    simpa only [hd] using Y.charpoly_monic.coeff_natDegree
  rw [ite_eq_right hg.ne',Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact hg)]

/-- Test the ideal on arbitrary characteristic-two algebras, including
non-reduced algebras where the determinant condition matters. -/
theorem equations_iff [Algebra K R] [CharP R 2] (Y : Sq n R) :
    LinearCone.ideal K n ≤ RingHom.ker (LinearCone.eval K Y).toRingHom ↔
      Y^2 = 0 ∧ determinant Y = Polynomial.X ^ n := by
  rw [eval_ideal,sq,determinant_coeff]
  change Equations ((glGenMatrix K n).map (LinearCone.eval K Y)) ↔ _
  rw [LinearCone.generic]
  constructor
  · intro h
    refine ⟨h.1,fun j hj ht => ?_⟩
    rw [← scalar _ ht]
    exact (relations (K := K) h).scalar j hj ht
  rintro ⟨hY,hs⟩
  exact ⟨hY,fun j hj => hs j hj.bounds.1 hj.bounds.2⟩

end
end PhaseTwo.ManuscriptLate.LinearCone.Minimal
