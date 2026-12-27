import AstraSprint.SL4Cohomology
import Extension2C.PoincareOrbits

/-!
Hexagon v1, Section 11.1, lines 3200–3210. The SL₄ numerator and degree
are unconditional. The concrete 14-dimensional Chevalley model has the same
Hilbert series. The abstract reductive G₂ result here still takes a Lie
identification, and no longer takes either cohomology dimension as input.
-/
namespace CharTwo.AstraSprint.SL4
noncomputable section
open CharTwo.Extension2C.PoincareAlgebra CharTwo.Extension2C.PoincareOrbits
open CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 1600000

attribute [local instance] G2SL4.SL4.finite_type

def numerator : Polynomial ℕ :=
  1 + 13 * Polynomial.X ^ 2 + 28 * Polynomial.X ^ 4 + 13 * Polynomial.X ^ 6 + Polynomial.X ^ 8

variable (K : Type) [Field K] [CharP K 2]

def g2Hilb : Formal.Series ℤ :=
  Formal.sum (fun q : ℕ => (Module.finrank K ((g2D K).piece (layer K q)) : ℤ))
    id Formal.locallyFinite_id

theorem g2Hilb_eq : g2Hilb K = hilbSeries (G2SL4.SL4.group K).internalGrading := by
  apply Formal.ext
  intro q
  rw [g2Hilb, Formal.coefficient_id, hilbSeries_coeff, g2_sl4_rank]
  have hh : (G2SL4.SL4.group K).internalGrading.part (q : ℤ) = (G2SL4.SL4.group K).Hq q := by
    ext x
    change x ∈ (G2SL4.SL4.group K).cupDegree (q : ℤ) ↔ _
    rw [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast]
  rw [hh]

variable [IsAlgClosed K]

/-- Section 11.1 on the concrete algebraic group SL₄. -/
theorem explicit_SL4 :
    (1 - seriesT ^ 2) ^ 8 * hilbSeries (G2SL4.SL4.group K).internalGrading =
      ofPoly (numerator.map (Nat.castRingHom ℤ)) ∧
    numerator.eval 1 = 56 ∧
    HasConeDegree (coneGradingReg (G2SL4.SL4.group K)) 8 28 :=
  poincare_SL4_explicit K (dimensions K).1 (dimensions K).2

/-- The same explicit numerator on the concrete restricted Lie algebra g₂. -/
theorem explicit_g2Lie :
    (1 - seriesT ^ 2) ^ 8 * g2Hilb K = ofPoly (numerator.map (Nat.castRingHom ℤ)) := by
  rw [g2Hilb_eq]
  exact (explicit_SL4 K).1

/-- The abstract group result using only the Lie identification beyond the type data. -/
theorem explicit_G2_of_iso
    {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (G : AffineGroup K A) (redG : G.Reductive) {F : G.Flag} {dG : F.Data}
    (htG : DegreeTable.HasType dG DegreeTable.typeG2) (scG : DegreeTable.SimplyConnected htG)
    (L : LieIsoPsl4 G) :
    hilbSeries G.internalGrading = hilbSeries (G2SL4.SL4.group K).internalGrading ∧
    (1 - seriesT ^ 2) ^ 8 * hilbSeries G.internalGrading =
      ofPoly (numerator.map (Nat.castRingHom ℤ)) ∧
    HasConeDegree (coneGradingReg G) 8 14 := by
  obtain ⟨he, h, d₁, d₂, _, hser, _, _, _, _, _, _, hdeg, _, _, _, hs⟩ :=
    poincare_SL4_and_G2 K G redG htG scG L
  obtain ⟨hp, _, _, hd⟩ := hs (dimensions K).1 (dimensions K).2
  subst h
  subst d₂
  exact ⟨he, hser, hdeg⟩

end
end CharTwo.AstraSprint.SL4
