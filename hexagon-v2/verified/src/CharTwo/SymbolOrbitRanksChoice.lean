import CharTwo.SymbolOrbitRanksTransport
import CharTwo.SymbolPairCoherence

/-! # The quotient and defect for arbitrary positive pairs -/

noncomputable section
namespace CharTwo.AffineGroup.Isomorphism
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)
    {F : G.Flag} {J : H.Flag} (b : F.Data) (d : J.Data)
    [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B] (red : H.Reductive)

def pullOrbitQuotient : (d.Γ ⧸ d.orbitImage) ≃ₗ[ℤ] (b.Γ ⧸ b.orbitImage) :=
  (i.matching red F J).orbitQuotient b d red

theorem pullOrbitQuotient_mk (x : d.Γ) :
    i.pullOrbitQuotient b d red (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        (⟨i.pullWeights red F J x.val,((i.matching red F J).gamma b d red _).mpr x.property⟩ :
          b.Γ) := rfl

theorem pullOrbitQuotient_direct {g : H.Point K}
    (c : (i.thenIso (inner g)).Alignment F J) :
    i.pullOrbitQuotient b d red = c.orbitQuotient b d red := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [i.pullOrbitQuotient_mk,c.orbitQuotient_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (fun e : J.P ≃ₗ[ℤ] F.P =>
    e x.val) (i.pullWeights_eq red F J c)))

include i red in
theorem orbit_invariant : b.f = d.f ∧ b.t₀ = d.t₀ :=
  (i.matching red F J).orbit_defect b d red

end CharTwo.AffineGroup.Isomorphism
