import PhaseTwo.DRefineFlag

/-! # Theorem D over any field on one absolute flag and any simply connected cover -/

namespace PhaseTwo.DRefine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 560000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] {F : (G.extendField L).Flag}
variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {Y : AffineGroup K B} (red : G.Reductive) {π : Y.Hom (Commutator.group red)}


theorem absolute_datum_iff (d : F.Data) :
    DerivedCover.Absolute red ↔ TypeAC d ∧ EtaleDerivedCover d := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  exact (absolute_closed_iff L red).symm.trans (flag_iff (red.extendField L) d)

/-- Neither the geometric testing flag nor the ground-field cover is selected by the proof. -/
theorem absolute_cover_iff (h : SchemeCover π) (d : F.Data) :
    DerivedCover.Absolute red ↔ TypeAC d ∧ Etale.Certificate π.pull := by
  let := charP_of_injective_algebraMap (algebraMap K L).injective 2
  rw [absolute_datum_iff red d, (derived_cover_diagonal red h d).2.2]

theorem absolute_order_iff (h : SchemeCover π) (d : F.Data) :
    DerivedCover.Absolute red ↔ TypeAC d ∧ Odd (Module.finrank K (isoKernel π)) := by
  rw [absolute_cover_iff red h d,derived_cover_order red h]

include red in
theorem absolute_affine (d : F.Data) (j : ℕ) :
    TypeAC d ∧ EtaleDerivedCover d ↔
      Nonempty (MvPolynomial (Fin j) G.Involutions ≃ₐ[K] MvPolynomial (Fin j) G.Cone) :=
  (absolute_datum_iff red d).symm.trans (theoremD_scheme_affine red j)

theorem theoremD_one_flag [CharP L 2] (h : SchemeCover π) (d : F.Data) :
    List.TFAE [TypeAC d ∧ Etale.Certificate π.pull,
      TypeAC d ∧ Odd (Module.finrank K (isoKernel π)), TypeAC d ∧ EtaleDerivedCover d,
      AbstractVarietyIso K G, StableAbstractVarietyIso K G, A1Contractible K G.Involutions,
      ∃! ψ, Ground.GeometricIntegration red L ψ] := by
  have t := theoremD_fixed_cover red L h
  have he := (absolute_cover_iff red h d).symm
  have ha := he.trans (absolute_fixed_iff red L h)
  tfae_have 1 ↔ 2 := he.trans (absolute_order_iff red h d)
  tfae_have 1 ↔ 3 := he.trans (absolute_datum_iff red d)
  tfae_have 1 ↔ 4 := ha.trans (t.out 1 3)
  tfae_have 1 ↔ 5 := ha.trans (t.out 1 4)
  tfae_have 1 ↔ 6 := ha.trans (t.out 1 5)
  tfae_have 1 ↔ 7 := ha.trans (t.out 1 6)
  tfae_finish

end
end PhaseTwo.DRefine
