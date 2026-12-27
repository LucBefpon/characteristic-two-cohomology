import PhaseTwo.DExtension
import PhaseTwo.SemisimpleUniversal
import PhaseTwo.DerivedCoverDiagonalization
import PhaseTwo.CoverAscentCriterion

/-!
# Testing Theorem D on any simply connected cover

Existence is independent of étaleness. Simple connectivity may be tested
over the original field. The order in the alternative criterion is the
dimension of the full coordinate algebra of the kernel.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open _root_.PhaseTwo.Rep

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {Y : AffineGroup K B} (red : G.Reductive) {π : Y.Hom (Commutator.group red)}

theorem derived_cover_scalar (h : SchemeCover π) (L : Type) [Field L] [Algebra K L] :
    SchemeCover (π.scalarExtension L) := by
  let := Commutator.finite red
  exact h.scalar L (commutator_semisimple red)

theorem derived_cover_order (h : SchemeCover π) :
    Etale.Certificate π.pull ↔ Odd (Module.finrank K (isoKernel π)) :=
  h.etale_iff_odd_order red (derived_cover_scalar red h (AlgebraicClosure K)).simply

variable {L : Type} [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2]

theorem derived_cover_diagonal (h : SchemeCover π) {F : (G.extendField L).Flag} (d : F.Data) :
    Nonempty (((SchemeKernel.equations π).scheme.extendField L).Isomorphism (RootKernel.group d)) ∧
      Module.finrank K (isoKernel π) = Nat.card (KernelChars d) ∧
      (Etale.Certificate π.pull ↔ EtaleDerivedCover d) := by
  have hs := (derived_cover_scalar red h L).simply
  exact ⟨h.ground_diagonal red hs d,h.kernel_order red hs d,h.ground_etale_iff red hs d⟩

theorem absolute_fixed_iff (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2]
    (h : SchemeCover π) :
    DerivedCover.Absolute red ↔ TypeACOnly (G.extendField L) ∧ Etale.Certificate π.pull := by
  rw [← absolute_closed_iff L]
  constructor
  · intro hac
    obtain ⟨F⟩ := flag_existence L _ (red.extendField L)
    obtain ⟨d⟩ := F.data_exists (red.extendField L)
    exact ⟨fun F d => (hac F d).1,(derived_cover_diagonal red h d).2.2.mpr (hac F d).2⟩
  rintro ⟨ht,he⟩ F d
  exact ⟨ht F d,(derived_cover_diagonal red h d).2.2.mp he⟩

theorem geometric_fixed_iff [IsAlgClosed K] (h : SchemeCover π) :
    DerivedCover.Geometric red ↔ TypeACOnly G ∧ Etale.Certificate π.pull := by
  rw [DerivedCover.geometric_iff]
  constructor
  · intro hac
    obtain ⟨F⟩ := flag_existence K G red
    obtain ⟨d⟩ := F.data_exists red
    exact ⟨fun F d => (hac F d).1,(h.commutator_etale_iff red d).mpr (hac F d).2⟩
  rintro ⟨ht,he⟩ F d
  exact ⟨ht F d,(h.commutator_etale_iff red d).mp he⟩

/-- Use any algebraically closed overfield for the absolute type and
any ground-field simply connected cover of the derived group.
Such a cover exists unconditionally by `derived_exists_cover`. -/
theorem theoremD_fixed_cover (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [CharP L 2]
    (h : SchemeCover π) :
    List.TFAE [TypeACOnly (G.extendField L) ∧ Etale.Certificate π.pull,
      TypeACOnly (G.extendField L) ∧ Odd (Module.finrank K (isoKernel π)),
      AbstractVarietyIso K G, StableAbstractVarietyIso K G, A1Contractible K G.Involutions,
      ∃! ψ, Ground.GeometricIntegration red L ψ] := by
  have t := theoremD_scheme_field red
  have he := absolute_fixed_iff red L h
  tfae_have 1 ↔ 2 := and_congr_right fun _ => derived_cover_order red h
  tfae_have 1 ↔ 3 := he.symm.trans (t.out 1 2)
  tfae_have 1 ↔ 4 := he.symm.trans (t.out 1 3)
  tfae_have 1 ↔ 5 := he.symm.trans (t.out 1 4)
  tfae_have 1 → 6 := fun u => Ground.unique_over_field red
    ((absolute_closed_iff L red).mpr (he.mpr u))
  tfae_have 6 → 3 := fun u => ⟨u.exists.choose⟩
  tfae_finish

end
end PhaseTwo
