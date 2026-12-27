import CharTwo.GeoCongruence
import CharTwo.Finite

/-!
# Lifting conjugacy of odd torsion through the nilradical

Only the finitely many coordinates of the pair need have nilpotent
differences. Their ideal is nilpotent even when the nilradical of the
test ring has no uniform exponent. The conjugating point commutes
with every simultaneous centralizer of the two inputs.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}

variable {I : Ideal R} {x y z : G.Point R} {n : ℕ}

theorem finite_differences [Algebra.FiniteType K A]
    (he : reduce (nilradical R) x = reduce (nilradical R) y) :
    ∃ I : Ideal R, I ≤ nilradical R ∧ (∃ m : ℕ, I^(2^m : ℕ) = ⊥) ∧ reduce I x = reduce I y := by
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let f (a : A) := x.eval a - y.eval a
  let I := Ideal.span (f '' (S : Set A))
  have hI : I ≤ nilradical R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,_,rfl⟩
    exact reduce_eq.mp he a
  have hf : I.FG := Submodule.fg_span (S.finite_toSet.image f)
  obtain ⟨m,hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := ⊥) hI hf
  refine ⟨I,hI,⟨m,bot_unique ((Ideal.pow_le_pow_right (Nat.lt_two_pow_self (n := m)).le).trans hm)⟩,?_⟩
  apply Point.ext
  apply AlgHom.ext_of_adjoin_eq_top hS
  intro a ha
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨_,ha,rfl⟩)

variable [CharP K 2] [Nontrivial R]

theorem lift_cyclic (hn : Odd n) (hx : x^n = 1) (hy : y^n = 1)
    (he : reduce I x = reduce I y) (m : ℕ) (hm : I^(2^m : ℕ) = ⊥) :
    ∃ g : G.Point R, reduce I g = 1 ∧ g*x*g⁻¹ = y ∧
      ∀ z, Commute z x → Commute z y → Commute z g := by
  induction m generalizing I x with
  | zero =>
    rw [pow_zero,pow_one] at hm
    subst I
    exact ⟨1,map_one _,by rw [one_mul,inv_one,mul_one,reduce_bot he],fun _ _ _ => Commute.one_right _⟩
  | succ m ih =>
    let u := average x y n
    have hu : reduce I u = 1 := by rw [show u = _ from rfl,map_average,he,average_self]
    have hu' : (u*x*u⁻¹)^n = 1 := by rw [conj_pow,hx,mul_one,mul_inv_cancel]
    rw [pow_succ',pow_mul] at hm
    obtain ⟨v,hv,hg,hc⟩ := ih hu' (first_conj hn hx hy he) hm
    have hv' : reduce I v = 1 :=
      (reduce_mono (Ideal.pow_le_self (by decide : 2 ≠ 0)) (hv.trans (map_one _).symm)).trans
        (map_one _)
    refine ⟨v*u,by rw [map_mul,hv',hu,one_mul],?_,?_⟩
    · rw [mul_inv_rev]
      simpa only [mul_assoc] using hg
    intro z hz ht
    have hzu := commute_average hz ht n
    exact (hc _ ((hzu.mul_right hz).mul_right hzu.inv_right) ht).mul_right hzu

variable [Algebra.FiniteType K A]

theorem conjugate_cyclic (hn : Odd n) (hx : x^n = 1) (hy : y^n = 1)
    (he : reduce (nilradical R) x = reduce (nilradical R) y) :
    ∃ g : G.Point R, reduce (nilradical R) g = 1 ∧ g*x*g⁻¹ = y ∧
      ∀ z, Commute z x → Commute z y → Commute z g := by
  obtain ⟨I,hI,⟨m,hm⟩,hi⟩ := finite_differences he
  obtain ⟨g,hg,hh,hc⟩ := lift_cyclic hn hx hy hi m hm
  exact ⟨g,(reduce_mono hI (hg.trans (map_one _).symm)).trans (map_one _),hh,hc⟩

theorem commute_odd (hn : Odd n) (hx : x^n = 1) (hy : y^n = 1)
    (he : reduce (nilradical R) x = reduce (nilradical R) y) (hc : Commute x y) : x = y := by
  obtain ⟨g,_,hg,hc'⟩ := conjugate_cyclic hn hx hy he
  rwa [(hc' x (Commute.refl _) hc).symm.eq,mul_inv_cancel_right] at hg

end
end CharTwo.Geometric
