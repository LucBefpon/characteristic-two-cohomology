import CharTwo.SymbolOrbit

/-!
# The velocities of a conjugated curve avoid the origin

The first-order part is computed in the Lie algebra defined by primitive
distributions. If all conjugated derivatives vanished over a nonzero test
algebra, conjugating back over its dual numbers would annihilate the
original tangent vector. Consequently the image of the family lies in the
puncture scheme-theoretically.
-/

namespace CharTwo.AffineGroup.Arc
open Symbol Polynomial
noncomputable section
set_option autoImplicit false

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] {G : AffineGroup K A}

theorem linear_coeff (d : G.Arc R) (a : A) :
    d.velocity (G.linearSymbol a) = (d.family a).coeff 1 := by
  rw [G.linearSymbol_apply, d.velocity_term, G.centered_apply, map_sub, AlgHom.commutes,
    coeff_sub]
  change _ - (C (algebraMap K R (G.ε a))).coeff 1 = _
  rw [coeff_C, ite_eq_right one_ne_zero, sub_zero]

variable (c : G.Arc K)

/-- Velocity at the identity as a primitive distribution. -/
def tangent : G.lie := G.tangentOfSymbol c.velocity.toLinearMap

theorem tangent_apply (a : A) : c.tangent.val.lin a = (c.family a).coeff 1 :=
  c.linear_coeff a

theorem conjugated_coeff (g : G.Point R) (a : A) (n : ℕ) :
    ((c.conjugated g).eval a).coeff n = g.eval ((c.orbit.family a).coeff n) := by
  rw [← c.orbit_eval g]
  exact coeff_map _ _

theorem over_coeff (a : A) (n : ℕ) :
    ((c.over R).eval a).coeff n = algebraMap K R ((c.family a).coeff n) :=
  coeff_map (algebraMap K R) _

theorem conjugated_center (g : G.Point R) (a : A) :
    ((c.conjugated g).eval a).coeff 0 = algebraMap K R (G.ε a) := by
  rw [← atScalar_zero (K := K), ← Point.extend_eval, c.conjugated_atScalar,
    c.specialize_zero, base_one, mul_one, mul_inv_cancel, Point.one_eval]

/-- A nonzero tangent vector stays nonzero at every conjugate, including
conjugation over test algebras with nilpotents. -/
theorem conjugated_nonzero [Nontrivial R] (ht : c.tangent ≠ 0) (g : G.Point R) :
    ∃ a : A, ((c.conjugated g).eval a).coeff 1 ≠ 0 := by
  by_contra! z
  have trivialJet : Point.extend (Jets.cut K 2) (c.conjugated g) = 1 := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    change Jets.cut K 2 _ = algebraMap K (Jets.Trunc R 2) (G.ε a)
    rw [← AlgHom.commutes (Jets.cut K 2), Jets.cut_eq_iff]
    apply X_pow_dvd_iff.mpr
    intro i hi
    change (((c.conjugated g).eval a - C (algebraMap K R (G.ε a))).coeff i) = 0
    rw [coeff_sub, coeff_C]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [ite_eq_left rfl, c.conjugated_center, sub_self]
    · rw [ite_eq_right one_ne_zero, z, sub_self]
  have horig : Point.extend (Jets.cut K 2) (c.over R) = 1 := by
    rw [conjugated, map_mul, map_mul, map_inv, mul_inv_eq_one] at trivialJet
    exact mul_left_cancel (trivialJet.trans (mul_one _).symm)
  apply ht
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [tangent_apply]
  have he := congrArg (fun x : G.Point (Jets.Trunc R 2) => x.eval a) horig
  change Jets.cut K 2 _ = algebraMap K (Jets.Trunc R 2) (G.ε a) at he
  rw [← AlgHom.commutes (Jets.cut K 2)] at he
  have hz := Jets.coeff_eq he (by decide : 1 < 2)
  change ((c.over R).eval a).coeff 1 = (C (algebraMap K R (G.ε a))).coeff 1 at hz
  rw [c.over_coeff, coeff_C, ite_eq_right one_ne_zero] at hz
  exact (algebraMap K R).injective (hz.trans (map_zero _).symm)

variable [CharP K 2] [Algebra.FiniteType K A]

theorem derivative_atVector : c.derivative = G.model.atVector c.tangent := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [derivative_X, Restricted.atVector_X, ← c.tangent_apply]
  exact G.coordLift_apply _ _

theorem tangent_rsq : G.rsq c.tangent = 0 := by
  apply (G.cone_equations c.tangent).mp
  rw [← c.derivative_atVector]
  rintro p ⟨n, hn⟩
  have hz : c.derivative (p^n) = 0 := c.derivative_equations hn
  rw [map_pow] at hz
  exact IsNilpotent.eq_zero (show IsNilpotent (c.derivative p) from ⟨n, hz⟩)

/-- A conjugated velocity has a nonzero coordinate over every nonzero
test algebra. Coordinates are chosen once at the identity. -/
theorem coord_nonzero [Nontrivial R] (ht : c.tangent ≠ 0) (g : G.Point R) :
    ∃ i : G.Index, g.eval ((c.orbit.family (G.coordLift i)).coeff 1) ≠ 0 := by
  obtain ⟨a, ha⟩ := c.conjugated_nonzero ht g
  by_contra! hz
  apply ha
  rw [c.conjugated_coeff, ← c.orbit.linear_coeff, G.linearSymbol_expand, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, map_mul, G.fromPolynomial_X, c.orbit.linear_coeff, hz, zero_mul]

theorem coeff_nonzero (ht : c.tangent ≠ 0) :
    ∃ i : G.Index, (c.orbit.family (G.coordLift i)).coeff 1 ≠ 0 := by
  let := G.coordinate_nontrivial
  exact c.coord_nonzero ht G.generic

/-- The pulled back coordinate squares cover the whole conjugating group. -/
theorem coordinate_cover [IsReduced A] (ht : c.tangent ≠ 0) :
    Ideal.span (Set.range (c.orbit.polyEv ∘ Vertex.squareClass G.polyD)) = ⊤ := by
  let I := Ideal.span (Set.range (c.orbit.polyEv ∘ Vertex.squareClass G.polyD))
  by_contra h
  have hp : I.radical ≠ ⊤ := fun he => h ((Ideal.radical_eq_top).mp he)
  let : Nontrivial (A ⧸ I.radical) := ⟨Ideal.Quotient.mk I.radical 1, 0,
    fun he => hp (I.radical.eq_top_iff_one.mpr (Ideal.Quotient.eq_zero_iff_mem.mp he))⟩
  let g : G.Point (A ⧸ I.radical) := ⟨Ideal.Quotient.mkₐ K _⟩
  obtain ⟨i, hi⟩ := c.coord_nonzero ht g
  have hc : c.orbit.polyEv (Vertex.squareClass G.polyD i) ∈ I :=
    Ideal.subset_span ⟨i, rfl⟩
  rw [polyEv_square] at hc
  exact hi (Ideal.Quotient.eq_zero_iff_mem.mpr ⟨2, hc⟩)

end
end CharTwo.AffineGroup.Arc
