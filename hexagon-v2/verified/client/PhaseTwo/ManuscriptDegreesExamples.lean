import PhaseTwo.ManuscriptDegreesExceptional
import PhaseTwo.ManuscriptLateClassicalG2Source
import AstraSprint.SL4G2Frame

/-! # The G₂ numbers and evenness on the actual cohomology groups -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.DegreeTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : ℕ} {R : CartanSystem n} {ht : HasType d R}
    (red : G.Reductive) (sc : SimplyConnected ht)

open CharTwo.Extension2C.PoincareAlgebra
attribute [local instance] G2SL4.SL4.finite_type

omit [IsAlgClosed K] in
theorem h_coeff (G : AffineGroup K A) (q : ℕ) :
    MvPowerSeries.coeff (Finsupp.single () q) (hilbSeries G.internalGrading) =
      (Module.finrank K (G.Hq q) : ℤ) := by
  rw [hilbSeries_coeff]
  have hh : G.internalGrading.part (q : ℤ) = G.Hq q := by
    ext x
    change x ∈ G.cupDegree (q : ℤ) ↔ _
    rw [AffineGroup.cupDegree, ite_eq_left (Int.natCast_nonneg q), Int.toNat_natCast]
  rw [hh]

theorem g2_numbers (hs : DerivedCover.Semisimple G) (ht : HasType d typeG2) :
    OnlyEven G ∧ Module.finrank K (G.Hq 2) = 21 ∧ Module.finrank K (G.Hq 4) = 168 ∧
      (1 - seriesT ^ 2) ^ 8 * hilbSeries G.internalGrading =
        ofPoly (AstraSprint.SL4.numerator.map (Nat.castRingHom ℤ)) := by
  let s := ManuscriptLate.Classical.g2_weights hs ht
  obtain ⟨he,hn,_⟩ := AstraSprint.SL4.explicit_G2 K G hs.reductive ht s
  have eq (q : ℕ) : Module.finrank K (G.Hq q) =
      Module.finrank K ((G2SL4.SL4.group K).Hq q) := by
    have hh := congrArg (MvPowerSeries.coeff (Finsupp.single () q)) he
    rw [h_coeff,h_coeff] at hh
    exact_mod_cast hh
  obtain ⟨h₂,h₄⟩ := AstraSprint.SL4.dimensions K
  exact ⟨type_G2 hs.reductive s,(eq 2).trans h₂,(eq 4).trans h₄,hn⟩

end
end PhaseTwo.ManuscriptDegrees
